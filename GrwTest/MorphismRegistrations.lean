/-
  Copyright (c) 2026 Florian Würmseer. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Florian Würmseer
-/

import Grw.Tactic

open Lean Meta Elab Tactic

namespace GrwTest.MorphismRegistrations

/-- Resolve the actual goal through the registered grw database. -/
elab "solve_grw " rel:term : tactic => withMainContext do
  let goal ← getMainGoal
  let rel ← elabTerm rel none
  let remaining ← _root_.dfs [goal] (Attribute.dbEx.getState (← getEnv)) rel
  unless remaining.isEmpty do
    let types ← remaining.mapM (fun id => id.getType)
    throwError "Unsolved registered morphism: {types}"
  replaceMainGoal []

universe u v w

example {A : Sort u} (x : A) : ProperProxy Eq x := by
  solve_grw (@Eq A)

example {A : Sort u} (R : relation A) (x : A) [ReflexiveProxy R] : Proper R x := by
  solve_grw R

example {A : Sort u} (R : relation A) : Subrel R R := by
  solve_grw R

example {A : Sort u} (R : relation A) [PER R] (x : A) : Proper (R ⟶ impl) (R x) := by
  solve_grw R

example {A : Sort u} (R : relation A) [Transitive R] : Proper (R ⟹ Eq ⟹ flip impl) R := by
  solve_grw R

example {A : Sort u} {B : Sort v} (f : A → B) : Proper (Eq ⟹ Eq) f := by
  solve_grw (@Eq A)

example {A : Sort u} {B : Sort v} {C : Sort w} (f : A → B → C) :
    Proper (Eq ⟹ Eq ⟹ Eq) f := by
  solve_grw (@Eq A)

example {A : Sort u} (P : A → Prop) : Proper (Eq ⟹ Iff) P := by
  solve_grw (@Eq A)

example {A : Sort u} {B : Sort v} (P : A → B → Prop) :
    Proper (Eq ⟹ Eq ⟹ flip impl) P := by
  solve_grw (@Eq A)

example {A : Sort u} {B : A → Sort v} (R S : ∀ a, relation (B a))
    (h : ∀ a, Subrel (R a) (S a)) : Subrel (forall_relation R) (forall_relation S) := by
  solve_grw (forall_relation R)

example {A : Sort u} {B : A → Sort v} (R S : ∀ a, relation (B a))
    (h : ∀ a, Normalizes (R a) (flip (S a))) :
    Normalizes (forall_relation R) (flip (forall_relation S)) := by
  solve_grw (forall_relation R)

-- Real rewrite proofs: the registered arithmetic morphisms must close all constraints.
example (a b : Nat) (h : a ≤ b) : a + 5 ≤ b + 5 := by
  grewrite [h]
  exact Nat.le_refl _

example (a b : Nat) (h : a ≤ b) : a * 5 ≤ b * 5 := by
  grewrite [h]
  exact Nat.le_refl _

example (a b c : Nat) (h : a < b) (finish : c < a + 5) : c < b + 5 := by
  grewrite [← h]
  exact finish

example (a b c : Nat) (h : a ≤ b) (finish : c ≤ a ^ 3) : c ≤ b ^ 3 := by
  grewrite [← h]
  exact finish

example (a b c : Int) (h : a ≤ b) (finish : c ≤ a + 5) : c ≤ b + 5 := by
  grewrite [← h]
  exact finish

example (a b c : Int) (h : a < b) (finish : c < a + 5) : c < b + 5 := by
  grewrite [← h]
  exact finish

example (c : Int) (hc : 0 ≤ c) : Proper (Int.le ⟹ Int.le) (Int.mul c) := by
  solve_grw Int.le

example (c : Int) (hc : 0 < c) : Proper (Int.lt ⟹ Int.lt) (Int.mul c) := by
  solve_grw Int.lt

example (c : Nat) (hc : 0 < c) : Proper (Nat.lt ⟹ Nat.lt) (Nat.mul c) := by
  solve_grw Nat.lt

-- Negative and zero coefficients must not acquire false monotonicity instances.
example : True := by
  fail_if_success have : Proper (Int.le ⟹ Int.le) (Int.mul (-1)) := by solve_grw Int.le
  trivial

example : True := by
  fail_if_success have : Proper (Nat.lt ⟹ Nat.lt) (Nat.mul 0) := by solve_grw Nat.lt
  trivial

-- Rocq's equality-based div/mod/pow registrations are covered by congruence.
example (a b n : Nat) (h : a = b) : (a / n) ^ 2 % n = (b / n) ^ 2 % n := by
  grewrite [h]
  rfl

end GrwTest.MorphismRegistrations
