/-
  Copyright (c) 2026 Florian Würmseer. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Florian Würmseer
-/

import GrwTest.Util.Assertions

open Lean Meta Elab Tactic
open private toHypInfo subrelInference from Grw.Tactic

/-! Constraint-generation regressions for function heads, binders, dependent
signatures, primitive matches, and rigid goal metavariables. -/

namespace GrwTest.Basic.Constraints


set_option linter.unusedVariables false

-- The lifting obligation must be returned along with the relation and morphism holes.
example (f g : Nat → Bool) (h : pointwiseRelation Nat Eq f g)
    (finish : f 0 = g 0) : f 0 = g 0 := by
  check_constraint_rewrite [h] => g 0 = g 0 with
    (relation Bool),
    (Subrel (pointwiseRelation Nat Eq) (pointwiseRelation Nat ?r)),
    (relation Bool),
    (ProperProxy ?s (g 0)),
    (Proper (?r ⟹ ?s ⟹ flip impl) Eq);
  exact finish

def subset (X Y : Nat → Prop) := ∀ n, X n → Y n

example (X Y : Nat → Prop) (h : subset X Y) (finish : X 0) : X 0 := by
  check_constraint_rewrite [h] => Y 0 with
    (Subrel ?r (flip impl)),
    (relation Prop),
    (Subrel subset (pointwiseRelation Nat ?r));
  exact finish

example (X Y : Nat → Prop) (h : subset X Y) (hp : X 0) : True := by
  check_constraint_rewrite [h] at hp => Y 0 with
    (Subrel ?r impl),
    (relation Prop),
    (Subrel subset (pointwiseRelation Nat ?r));
  trivial

private def inspectFunctionHead (original rule expected : Expr) (sideGoalCount : Nat) : MetaM Unit :=
  withoutModifyingState do
    let info ← toHypInfo rule
    let (constraints, .success result) ← _root_.Tactic.subterm original none true 0 info
      | throwError "No rewrite"
    check result.rewPrf
    unless ← isDefEq (← inferType result.rewPrf)
        (mkApp2 result.rewCar original result.rewTo) do
      throwError "Wrong proof type"
    unless ← isDefEq result.rewTo expected do
      throwError "Wrong result: {result.rewTo}"
    let ruleIds ← result.rewMVars.flatMapM fun e => return (← getMVars e).toList
    for id in ← getMVars (← instantiateMVars result.rewPrf) do
      unless constraints.contains id || ruleIds.contains id do
        throwError "Unreported proof hole: {← id.getType}"
    unless result.rewMVars.length == sideGoalCount do
      throwError "Lost lemma side goals"

example (f g : Nat → Nat) (a : Nat) (h : f = g) : f (f a) = g (g a) := by
  run_tac withMainContext do
    let target ← getMainTarget
    inspectFunctionHead target.getAppArgs[1]!
      (← getLocalDeclFromUserName (Name.mkSimple "h")).toExpr target.getAppArgs[2]! 0
  rw [h]

example (f g : Nat → Nat) (a : Nat) (h : ∀ n : Nat, f = g) : f a = g a := by
  run_tac withMainContext do
    let target ← getMainTarget
    inspectFunctionHead target.getAppArgs[1]!
      (← getLocalDeclFromUserName (Name.mkSimple "h")).toExpr target.getAppArgs[2]! 1
  exact congrArg (fun t => t a) (h 0)




example (K : Nat → Nat → Nat → Type)
    (T : Nat → (a b c : Nat) → K a b c → Prop)
    (i j : Nat) (h : i ≤ j) (a b c : Nat) (k : K a b c)
    (family : ∀ a b c, relation (K a b c))
    (proxy : ProperProxy (family a b c) k)
    (morphism : Proper (Nat.le ⟹ forall_relation (fun a => forall_relation (fun b =>
      forall_relation (fun c => family a b c ⟹ impl)))) T)
    (finish : T i a b c k) : T j a b c k := by
  check_constraint_rewrite [← h] => T i a b c k with
    (∀ a b c, relation (K a b c)),
    (ProperProxy ((?r : ∀ a b c, relation (K a b c)) a b c) k),
    (Proper (Nat.le ⟹ forall_relation (fun a => forall_relation (fun b =>
      forall_relation (fun c => (?r : ∀ a b c, relation (K a b c)) a b c ⟹ impl)))) T);
  -- Solve the obligations explicitly and use the generated proof in the theorem.
  run_tac withMainContext do
    let info ← toHypInfo (← getLocalDeclFromUserName (Name.mkSimple "h")).toExpr
    let goal ← getMainGoal
    let (constraints, .success result) ← _root_.Tactic.subterm (← goal.getType)
      (mkConst ``impl) false 0 info | throwError "No rewrite"
    let [r, p, m] := constraints | throwError "Unexpected obligations"
    r.assign (← getLocalDeclFromUserName (Name.mkSimple "family")).toExpr
    p.assign (← getLocalDeclFromUserName (Name.mkSimple "proxy")).toExpr
    m.assign (← getLocalDeclFromUserName (Name.mkSimple "morphism")).toExpr
    replaceMainGoal (← goal.apply (← instantiateMVars result.rewPrf))
  exact finish

universe u v
example (K : (n : Nat) → Fin n → Type u)
    (T : Nat → (n : Nat) → (x : Fin n) → K n x → Prop)
    (i j : Nat) (h : i ≤ j) (n : Nat) (x : Fin n) (k : K n x)
    (finish : T j n x k) : T j n x k := by
  check_constraint_rewrite [← h] => T i n x k with
    (∀ a : Nat, ∀ b : Fin a, relation (K a b)),
    (ProperProxy ((?r : ∀ a : Nat, ∀ b : Fin a, relation (K a b)) n x) k),
    (Proper (Nat.le ⟹ forall_relation (fun a => forall_relation (fun b =>
      (?r : ∀ a : Nat, ∀ b : Fin a, relation (K a b)) a b ⟹ impl))) T);
  exact finish

example (K : Nat → Type) (F : Nat → (n : Nat) → K n)
    (i j : Nat) (h : i ≤ j) (n : Nat) (P : K n → Prop) (finish : P (F i n)) :
    P (F i n) := by
  check_rewrite_result [h] => P (F j n)
  exact finish

example (K : Nat → Type) (F : (n : Nat) → K n → Prop)
    (i j : Nat) (h : i ≤ j) (k : K i) (finish : F i k) : F i k := by
  run_tac withMainContext do
    withoutModifyingState do
      let info ← toHypInfo (← getLocalDeclFromUserName (Name.mkSimple "h")).toExpr
      let rejected ← try
        discard <| _root_.Tactic.subterm (← getMainTarget) none true 0 info
        pure false
      catch ex =>
        pure ((← ex.toMessageData.toString) ==
          "Cannot rewrite a dependent argument without transporting subsequent arguments")
      unless rejected do throwError "Dependent index rewrite was not rejected"
  exact finish

example (f g : Nat → Nat → Nat) (op : Nat → Nat → Nat) (a b c d : Nat)
    (h : ∀ n m, f n m = g n m) (finish : op (f a b) (f c d) = 0) :
    op (f a b) (f c d) = 0 := by
  check_rewrite_result [h] => op (g a b) (g c d) = 0
  exact finish

example (f : Nat → Nat → Nat) (g : Nat → Nat) (op : Nat → Nat → Nat)
    (a b c : Nat) (h : ∀ n, f n n = g n) (finish : op (f a b) (f c c) = 0) :
    op (f a b) (f c c) = 0 := by
  check_rewrite_result [h] => op (f a b) (g c) = 0
  exact finish

example (f : Nat → Nat → Nat) (g : Nat → Nat) (n : Nat) (h : f 0 = g) :
    f 0 n = g n := by
  check_rewrite_result [h] => g n = g n
  rw [h]

example (P Q : Nat → Prop) (h : ∀ x, P x ↔ Q x) (finish : ∀ x, P x) : ∀ x, P x := by
  check_constraint_rewrite [h] => (∀ x, Q x) with
    (Proper (pointwiseRelation Nat Iff ⟹ flip impl) (all Nat));
  exact finish

example (P Q : Nat → Prop) (h : ∀ x, P x ↔ Q x)
    (finish : (∀ x, P x) ∧ (∀ y, P y)) : (∀ x, P x) ∧ (∀ y, P y) := by
  check_rewrite_result [h] => (∀ x, Q x) ∧ (∀ y, Q y)
  exact finish

example (P Q : Prop) (h : P ↔ Q) (finish : ∀ n : Nat, P ∧ n = n) :
    ∀ n : Nat, P ∧ n = n := by
  check_rewrite_result [h] => ∀ n : Nat, Q ∧ n = n
  exact finish

example (P Q : Prop) (h : P ↔ Q) (finish : Nat → P) : Nat → P := by
  check_rewrite_result [h] => Nat → Q
  exact finish

example (A : Sort u) (B : Sort v) (a b : B) (h : a = b)
    (P : (A → B) → Prop) (finish : P (fun _ => a)) : P (fun _ => a) := by
  check_rewrite_result [h] => P (fun _ => b)
  exact finish

example (a b : Nat) (h : Nat → no_index (a ≤ b)) : a ≤ b := by
  check_rewrite_result [h] => b ≤ b
  exact h 0

example (A : Type) (r : relation A) (a b : A) (h : r a b)
    (P : A → Prop) (c : Bool) (finish : P (if c then a else a)) :
    P (if c then a else a) := by
  check_constraint_rewrite [h] => P (if c then b else a) with
    (Subrel r Eq), (Proper (Eq ⟹ flip impl) P);
  exact finish

example (A : Type) (r : relation A) (a b : A) (h : r a b)
    (P : A → Prop) (c : Bool) (finish : P (match c with | true => a | false => b)) :
    P (match c with | true => a | false => b) := by
  check_constraint_rewrite [h] => P (if c then b else b) with
    (Subrel r Eq), (Proper (Eq ⟹ flip impl) P);
  cases c <;> exact finish

example (A : Sort u) (c : Bool) (a b : A) :
    (match c with | true => a | false => b) = (if c then a else b) := by
  cases c <;> rfl

example : ∃ n : Nat, n < 2 := by
  have h : 1 < 2 := by decide
  refine ⟨?_, ?_⟩
  on_goal 2 =>
    run_tac withMainContext do
      withoutModifyingState do
        let original ← getMainTarget
        let args := original.getAppArgs
        let witness := args[args.size - 2]!
        unless witness.isMVar do throwError "Expected an opaque goal witness"
        let info ← toHypInfo (← getLocalDeclFromUserName (Name.mkSimple "h")).toExpr
        let (constraints, .success result) ← _root_.Tactic.subterm original (mkConst ``impl) false 0 info
          | throwError "No rewrite"
        if ← witness.mvarId!.isAssignedOrDelayedAssigned then
          throwError "Matching assigned an existing goal witness"
        let expected := mkAppN original.getAppFn (args.set! (args.size - 1) (mkNatLit 1))
        unless ← isDefEq result.rewTo expected do throwError "Wrong opaque-witness replacement"
        check result.rewPrf
  on_goal 2 =>
    grewrite [← h]
    run_tac withMainContext do
      let target ← getMainTarget
      let args := target.getAppArgs
      unless ← isDefEq args.back! (mkNatLit 1) do throwError "Opaque target was not rewritten"
      if ← args[args.size - 2]!.mvarId!.isAssignedOrDelayedAssigned then
        throwError "Rewriting assigned the existing witness"
  all_goals first
    | exact 0
    | decide
    | (try intros); apply Nat.lt_trans <;> assumption

example (P Q R : Prop) (h₁ : P ↔ Q) (h₂ : Q ↔ R) (hp : P) : R := by
  have hs : Subrel Iff impl := ⟨fun h => h.mp⟩
  grewrite [h₁, h₂] at hp
  guard_hyp hp : R
  exact hp
  all_goals first | exact hs | exact hs.subrelation


end GrwTest.Basic.Constraints
