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

syntax "check_rewrite_result " "[" rw "]" " => " term : tactic

elab_rules : tactic
  | `(tactic| check_rewrite_result [$rule:rw] => $expected:term) => withMainContext do
    withoutModifyingState do
      let (name, forward) ← match rule with
        | `(rw| ← $id:ident) => pure (id.getId, false)
        | `(rw| $id:ident) => pure (id.getId, true)
        | _ => throwUnsupportedSyntax
      let original ← getMainTarget
      let expected ← elabTerm expected none
      let info ← toHypInfo (← getLocalDeclFromUserName name).toExpr
      let desired ← if forward then mkAppM ``flip #[mkConst ``impl] else pure (mkConst ``impl)
      let (constraints, .success result) ← _root_.Tactic.subterm original desired forward 0 info
        | throwError "No rewrite"
      let lhs := if forward then original else result.rewTo
      let rhs := if forward then result.rewTo else original
      let (proof, _, extra) ← subrelInference result.rewPrf result.rewCar desired lhs rhs
      check proof
      unless ← isDefEq (← inferType proof) (mkApp2 desired lhs rhs) do
        throwError "Wrong proof type or direction"
      unless ← isDefEq result.rewTo expected do
        throwError "Wrong replacement: {result.rewTo}"
      let ruleIds ← result.rewMVars.flatMapM fun e => return (← getMVars e).toList
      for id in ← getMVars (← instantiateMVars proof) do
        unless (extra ++ constraints).contains id || ruleIds.contains id do
          throwError "Unreported proof hole: {← id.getType}"

