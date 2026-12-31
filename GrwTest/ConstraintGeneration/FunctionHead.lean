/-
  Copyright (c) 2026 Florian Würmseer. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Florian Würmseer
-/

import Grw.Tactic
import Batteries.Tactic.OpenPrivate

open Lean Meta Elab Tactic
open private toHypInfo subrelInference from Grw.Tactic

/-! Check generated constraints and proof types without running proof search. -/

syntax "check_constraint_rewrite " "[" rw "]" (" at " ident)? " => " term
  " with " term,+ ";" : tactic

elab_rules : tactic
  | `(tactic| check_constraint_rewrite [$rule:rw] $[at $location:ident]?
      => $replacement:term with $expected:term,*;) => withMainContext do
    withoutModifyingState do
      let (name, forward) ← match rule with
        | `(rw| ← $id:ident) => pure (id.getId, false)
        | `(rw| $id:ident) => pure (id.getId, true)
        | _ => throwUnsupportedSyntax
      let lctx ← getLCtx
      let some decl := lctx.findDecl? (fun decl =>
        if decl.userName == name then some decl else none) | throwError "Unknown rule {name}"
      let info ← toHypInfo decl.toExpr
      let original ← match location with
        | none => getMainTarget
        | some id => do
          let some decl := lctx.findDecl? (fun decl =>
            if decl.userName == id.getId then some decl else none) | throwError "Unknown hypothesis {id}"
          pure decl.type
      let desired ← if forward == location.isSome then pure (mkConst ``impl)
        else mkAppM ``flip #[mkConst ``impl]
      let (constraints, .success result) ← _root_.Tactic.subterm original desired forward 0 info
        | throwError "No rewrite generated"
      let (proof, _, extra) ← subrelInference result.rewPrf result.rewCar desired
      let constraints := extra ++ constraints
      check proof
      let proofType := if forward then mkApp2 desired original result.rewTo
        else mkApp2 desired result.rewTo original
      unless ← isDefEq (← inferType proof) proofType do
        throwError "Generated proof has the wrong direction or type"
      let ruleIds ← result.rewMVars.flatMapM fun e => return (← getMVars e).toList
      for id in ← getMVars (← instantiateMVars proof) do
        unless constraints.contains id || ruleIds.contains id do
          throwError "Unreported proof hole: {← id.getType}"
      unless ← isDefEq result.rewTo (← elabTerm replacement none) do
        throwError "Unexpected replacement: {result.rewTo}"
      let types ← constraints.toArray.mapM (·.getType)
      unless types.size == expected.getElems.size do
        throwError "Expected {expected.getElems.size} constraints, got {types.size}: {types}"
      for (type, expectedType) in types.zip expected.getElems do
        unless ← isDefEq type (← elabTerm expectedType none) do
          throwError "Unexpected constraint: {type}"

namespace GrwTest.ConstraintGeneration.FunctionHead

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

end GrwTest.ConstraintGeneration.FunctionHead
