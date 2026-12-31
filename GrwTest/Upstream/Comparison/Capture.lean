/-
  Copyright (c) 2026 Florian Würmseer. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Florian Würmseer
-/

import Grw.Tactic
import Batteries.Tactic.OpenPrivate

/-! Test-only capture of constraints before `grewrite` starts proof search. -/

open Lean Meta Elab Tactic
open Lean.Parser.Tactic (rwRule)
open private toHypInfo subrelInference from Grw.Tactic

namespace GrwTest.Upstream.Comparison

private def render (e : Expr) : MetaM String := do
  withOptions (fun options => options.setBool `pp.funBinderTypes true) do
    return (← ppExpr (← instantiateMVars e)).pretty

private def emit (fields : List (String × Json)) : TacticM Unit := do
  IO.println ("GRW_CAPTURE " ++ (Json.mkObj fields).compress)

syntax "capture_grewrite " str "[" rw,+ "]" (" at " ident)? : tactic

elab_rules : tactic
  | `(tactic| capture_grewrite $label:str [$rules:rw,*] $[at $location:ident]?) =>
    withMainContext do
      let (sourceFirst, sourceForward) ← match rules.getElems[0]! with
        | `(rw| ← $id:ident) => pure (id.getId.toString, false)
        | `(rw| $id:ident) => pure (id.getId.toString, true)
        | _ => throwUnsupportedSyntax
      -- Match the algorithm's source processing order.
      for rule in rules.getElems do withMainContext do
        let (name, forward) ← match rule with
          | `(rw| ← $id:ident) => pure (id.getId, false)
          | `(rw| $id:ident) => pure (id.getId, true)
          | _ => throwUnsupportedSyntax
        let mut locals : Array Json := #[]
        for decl in ← getLCtx do
          unless decl.isImplementationDetail do
            locals := locals.push (Json.mkObj [("name", toJson decl.userName.toString),
              ("type", toJson (← render decl.type))])
        let before ← match location with
          | none => (← getMainGoal).getType
          | some id => do
            let decl ← getLocalDeclFromUserName id.getId
            pure decl.type
        let base := [("case", toJson label.getString), ("rule", toJson name.toString),
          ("forward", toJson forward), ("location", toJson (location.map (·.getId.toString))),
          ("context", toJson locals),
          ("source_first_rule", toJson sourceFirst), ("source_first_forward", toJson sourceForward),
          ("before", toJson (← render before))]
        try
          withoutModifyingState do
            let goal ← getMainGoal
            let lctx ← getLCtx
            let target ← match location with
              | none => goal.getType
              | some id =>
                let decl ← getLocalDeclFromUserName id.getId
                pure decl.type
            let proof ← match lctx.findFromUserName? name with
              | some decl => pure decl.toExpr
              | none => mkConstWithFreshMVarLevels name
            let introducedFrom := (← getMCtx).mvarCounter
            let info ← toHypInfo proof
            let desired ← if forward == location.isSome then
                pure (mkConst ``impl)
              else mkAppM ``flip #[mkConst ``impl]
            let (constraints, result) ← _root_.Tactic.subterm target desired forward 0 info
            match result with
            | .id => emit (base ++ [("status", toJson "no_rewrite"),
                ("before", toJson (← render target))])
            | .success result =>
              let lhs := if forward then target else result.rewTo
              let rhs := if forward then result.rewTo else target
              let (proof, _, extra) ← subrelInference result.rewPrf result.rewCar desired lhs rhs
              check proof
              unless ← isDefEq (← inferType proof) (mkApp2 desired lhs rhs) do
                throwError "Generated proof has the wrong type or direction"
              let ids := extra ++ constraints
              let ruleIds ← result.rewMVars.flatMapM fun e => return (← getMVars e).toList
              let proofHoles ← getMVars (← instantiateMVars proof)
              for id in proofHoles do
                unless ids.contains id || ruleIds.contains id || (← id.getDecl).index < introducedFrom do
                  throwError "Unreported proof hole: {← id.getType}"
              let constraints ← ids.toArray.mapM fun id => do render (← id.getType)
              let proofTypes ← proofHoles.mapM fun id => do render (← id.getType)
              emit (base ++ [("status", toJson "generated"),
                ("after", toJson (← render result.rewTo)),
                ("constraints", toJson constraints),
                ("proof_holes", toJson proofTypes),
                ("rule_goals", toJson (← result.rewMVars.toArray.mapM fun e => do render (← inferType e)))])
        catch ex =>
          emit (base ++ [("status", toJson "generation_error"),
            ("error", toJson (← ex.toMessageData.toString))])
        let term := mkIdent name
        let rule ← if forward then `(rwRule| $term:ident) else `(rwRule| ← $term:ident)
        let singleton := #[rule]
        let stx ← match location with
          | none => `(rewrite| grewrite [$singleton:rwRule,*])
          | some id => `(rewrite| grewrite [$singleton:rwRule,*] at $id:ident)
        _root_.Tactic.algorithm stx

end GrwTest.Upstream.Comparison

syntax "capture_constraints " str "[" rw,+ "]" (" at " ident)? : tactic

elab_rules : tactic
  | `(tactic| capture_constraints $label:str [$rules:rw,*] $[at $location:ident]?) => do
    let command ← match location with
      | none => `(tactic| capture_grewrite $label [$rules:rw,*])
      | some id => `(tactic| capture_grewrite $label [$rules:rw,*] at $id)
    withoutModifyingState <| evalTactic command
