/-
  Copyright (c) 2026 Florian Würmseer. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Florian Würmseer
-/

import Grw.Tactic
namespace GrwTest.ProofSearch
example (P Q : Prop) (h : P ↔ Q) (finish : Q) : P := by
  grewrite [h]
  exact finish
example {A : Type} (R : relation A) (f : A → A) (P : A → Prop)
    [Equiv R] [Proper (R ⟹ R) f] [Proper (R ⟹ Iff) P]
    (x y : A) (h : R x y) (finish : P (f y)) : P (f x) := by
  grewrite [h]
  exact finish
example (P Q : Nat → Prop) (h : ∀ x, P x ↔ Q x)
    (finish : ∀ x, Q x) : ∀ x, P x := by
  grewrite [h]
  exact finish

-- The paired Rocq trace uses a constructor followed by a predicate morphism.
example {A : Type} (R : relation A) (add : Nat → A → A) (P : A → Prop)
    [Equiv R] [Proper (Eq ⟹ R ⟹ R) add] [Proper (R ⟹ Iff) P]
    (n : Nat) (x y : A) (h : R x y) (finish : P (add n y)) : P (add n x) := by
  grewrite [h]
  exact finish
example {A : Type} (f g : A → A) (a : A) (h : f = g) : f (f a) = g (g a) := by
  grewrite [h]
  rfl


example (P Q : Prop) (h : P ↔ Q) (finish : P) : Q := by
  grewrite [← h]
  exact finish

example (P Q R : Prop) (h₁ : P ↔ Q) (h₂ : Q ↔ R) (hp : P) : R := by
  grewrite [h₁, h₂] at hp
  exact hp

example {A : Type} (f g : A → A) (a : A) (h : f = g) : f a = g a := by
  grewrite [h]
  rfl

example (op : Nat → Nat → Nat) (f g : Nat → Nat) (a b : Nat)
    (h : ∀ x, f x = g x) : op (f a) (f b) = op (g a) (g b) := by
  grewrite [h]
  rfl

-- The relation family is supplied locally, and its dependent indices stay fixed.
example (K : Nat → Type) (T : Nat → (n : Nat) → K n → Prop)
    (family : ∀ n, relation (K n)) (i j n : Nat) (k : K n) (h : i ≤ j)
    (proxy : ProperProxy (family n) k)
    (morphism : Proper (Nat.le ⟹ forall_relation (fun n => family n ⟹ impl)) T)
    (finish : T i n k) : T j n k := by
  grewrite [← h]
  exact finish

open Lean Meta Elab Tactic

section Backtracking
class Choice (n : Nat) : Prop where
  chosen : True
class Accept (n : Nat) : Prop where
  allowed : n = 1

-- Higher percentages are preferred in this repo.
theorem choiceBad : Choice 0 := ⟨True.intro⟩
theorem choiceGood : Choice 1 := ⟨True.intro⟩
theorem acceptGood : Accept 1 := ⟨rfl⟩
attribute [local grw 200%] choiceBad
attribute [local grw 100%] choiceGood acceptGood

-- Reject the first successful hint when another goal sharing its parameter fails.
example : True := by
  run_tac withMainContext do
    let n ← mkFreshExprMVar (mkConst ``Nat)
    let choice ← mkFreshExprMVar (mkApp (mkConst ``Choice) n)
    let accept ← mkFreshExprMVar (mkApp (mkConst ``Accept) n)
    let remaining ← _root_.dfs [choice.mvarId!, accept.mvarId!]
      (Attribute.dbEx.getState (← getEnv)) (← mkAppOptM ``Eq #[some (mkConst ``Nat)])
    unless remaining.isEmpty do throwError "Shared obligations were not closed"
    unless (← instantiateMVars n) == mkNatLit 1 do throwError "Failed branch was not rolled back"
    check (← instantiateMVars choice)
    check (← instantiateMVars accept)
  trivial

-- Failed search must leave the original obligation unassigned.
example : True := by
  run_tac withMainContext do
    let accept ← mkFreshExprMVar (mkApp (mkConst ``Accept) (mkNatLit 0))
    let remaining ← _root_.dfs [accept.mvarId!] (Attribute.dbEx.getState (← getEnv))
      (← mkAppOptM ``Eq #[some (mkConst ``Nat)])
    unless remaining == [accept.mvarId!] do throwError "Failure changed the returned obligation"
    if ← accept.mvarId!.isAssignedOrDelayedAssigned then
      throwError "Failed search retained a proof assignment"
  trivial
end Backtracking

section Cycles
class Impossible : Prop where
  contradiction : False
theorem cycle (h : Impossible) : Impossible := h
attribute [local grw] cycle

-- A cyclic hint must terminate and leave its unsolved obligation available.
example : True := by
  run_tac withMainContext do
    let goal ← mkFreshExprMVar (mkConst ``Impossible)
    let remaining ← _root_.dfs [goal.mvarId!] (Attribute.dbEx.getState (← getEnv))
      (← mkAppOptM ``Eq #[some (mkConst ``Nat)])
    unless remaining == [goal.mvarId!] do throwError "Cyclic search changed the obligation"
    if ← goal.mvarId!.isAssignedOrDelayedAssigned then
      throwError "Cyclic search retained a partial proof"
  trivial
end Cycles
end GrwTest.ProofSearch
