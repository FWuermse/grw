/-
  Copyright (c) 2025 Florian Würmseer. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Florian Würmseer
-/

import Lean.Elab.Tactic
import Lean.Meta.Tactic.Backtrack
import Grw.Morphism
import Grw.Arithmetic
import Batteries

attribute [grw] Nat.le_trans Nat.lt_trans

open Lean
open Lean.Meta
open Lean.Elab.Tactic
open Attribute
/--
See (https://github.com/coq/coq/pull/13969)[Coq]
-/
private def inferRelation (goal : MVarId) (name : Name) : MetaM <| List MVarId := do
  let type ← goal.getType
  let .app (.const ``relation _) (.sort 0) := type | throwError "Cannot infer relation"
  goal.apply <| ← mkConstWithFreshMVarLevels name

private def solveRespectfulN (goal : MVarId) : MetaM MVarId := do
  -- check if goal is isolated respectful chain
  let type ← goal.getType
  let isLam := (← whnf type.getAppFn).isLambda
  let type ← inferType type.getAppFn
  if let .app (.const ``relation _) arrow := type then
    if (← whnf arrow).arrow?.isSome && isLam then
      let subgoal ← unfoldTarget goal ``respectful
      let subgoal ← subgoal.intros
      return subgoal.snd
  throwError m!"{type} is not of type (τ₀ ⟹ ... ⟹ τₙ)"

private def unfoldName (name : Name) (goal : MVarId) : MetaM MVarId := do
  let type ← goal.getType
  let hasFlip := type.find? (
    match . with
    | .const n _ => n == name
    | _ => false)
  if hasFlip.isSome then
    return ← unfoldTarget goal name
  throwError m!"No definition {name} occurs in term {type}"

private def unfoldSymRflTran (goal : MVarId) : MetaM MVarId := do
  for constructor in [``Reflexive.mk, ``Symmetric.mk, ``Transitive.mk] do
    try
      let unfoldRefl := mkConstWithFreshMVarLevels constructor
      let subgoals ← commitIfNoEx do goal.apply (← unfoldRefl)
      let subgoals ← subgoals.mapM MVarId.intros
      -- TODO: does invariant subgoal.length == 1 hold?
      return subgoals.get! 0 |>.snd
    catch _ =>
      continue
  throwError "All constructors failed"

abbrev NewGoalsM := MetaM <| List MVarId

private def tryTactic (subgoals : List MVarId) (name : String) (tactic : MVarId → MetaM MVarId) : NewGoalsM := do
  withTraceNode `Meta.Tactic.grewrite (fun _ => return m!"Try tactic {name}") do
  let mut subgoals := subgoals
  for goal in subgoals do
    try
      let unfolded ← tactic goal
      subgoals := subgoals.replace goal unfolded
      trace[Meta.Tactic.grewrite]m!"✅️ applied tactic {name} on {← goal.getType}, now: {← unfolded.getType}"
    catch _ =>
      trace[Meta.Tactic.grewrite]m!"No progress with {name}: {← goal.getType}"
  return subgoals

private def tryHyp (goal : MVarId) (hyp : Expr) : MetaM <| Except MVarId <| List MVarId := do
  withTraceNode `Meta.Tactic.grewrite (fun _ => return m!"Try hyp {hyp}") do
  let mut subgoals := []
  try
    subgoals ← goal.apply hyp
    trace[Meta.Tactic.grewrite]m!"✅️ applied hint {hyp}"
    return .ok subgoals
  catch e =>
    trace[Meta.Tactic.grewrite]m!"\t❌️ Could not apply hint: \n\t {e.toMessageData}"
    return .error goal

private def relCmp (a b : Expr) : MetaM Bool := do
  let T₁ ← match a with
  | .app (.const ``relation _) T => pure T
  | .forallE _ T (.forallE _ T' b _) _ =>
    if T == T' && b == .sort 0 then
      pure T
    else
      return false
  | _ => return false
  let T₂ ← match b with
  | .app (.const ``relation _) T => pure T
  | .forallE _ T (.forallE _ T' b _) _ =>
    if T == T' && b == .sort 0 then
      pure T
    else
      return false
  | _ => return false
  return T₁ == T₂

private def tryClose (goals : List MVarId) : MetaM Bool := do
  withTraceNode `Meta.Tactic.grewrite (fun _ => return m!"Try close") do
  for goal in goals do
    try
      goal.assumption
      trace[Meta.Tactic.grewrite]m!"✅️ assumption solved goal {← goal.getType}"
    catch _ =>
      trace[Meta.Tactic.grewrite]m!"❌️ Assumption on {← goal.getType} failed"
  if goals.isEmpty then
    trace[Meta.Tactic.grewrite]"🏁 no more open goals"
    return true
  /-
  TODO: store tactics based on what they could possibly simplify (e.G. Proper for solveProper)
  Check mathlib for tactic registration. (see Lean.registerTagAttribute, persistantEnvExtension)
  Env extension as discrtree (check simp attribute)
  serialise Discrtree keys
  -/
  let mut subgoals := goals
  subgoals ← tryTactic subgoals "unfoldSRT" (unfoldSymRflTran)
  subgoals ← tryTactic subgoals "⟹...⟹" (solveRespectfulN)
  subgoals ← tryTactic subgoals "unfold flip" (unfoldName ``flip)
  subgoals ← tryTactic subgoals "unfold impl" (unfoldName ``impl)
  let sc ← Simp.Context.mkDefault
  subgoals ← tryTactic subgoals "simp_all" fun g => do
    match ← simpAll g sc with
    | (.some r, _) => pure r
    | (_, _) => throwError "simp_all made no progress"
  if subgoals.isEmpty then
    trace[Meta.Tactic.grewrite]"🏁 no more open goals"
    return true
  else
    return false

/-- Rocq's typeclasses eauto uses prioritized depth-first resolution with
unification, local hypotheses, and backtracking across dependent obligations
(tactics/class_tactics.ml, Search.hints_tac and search_fixpoint). Reuse Lean's
backtracking engine while retaining the existing grw database and priorities. -/
def dfs (goals : List MVarId) (hintDB : DiscrTree (Name × Nat)) (proofRel : Expr) :
    MetaM (List MVarId) := do
  let sc ← Simp.Context.mkDefault
  let definitions ← [``respectful, ``pointwiseRelation, ``forall_relation, ``impl, ``all,
    ``flip, ``Subrelation].foldlM SimpTheorems.addDeclToUnfold {}
  let sc := sc.setSimpTheorems (sc.simpTheorems.push definitions)
  -- Morphisms.v tries equality first for ProperProxy.
  let (proxies, remaining) ← goals.partitionM fun goal => do
    pure ((← goal.getType).getAppFn.isConstOf ``ProperProxy)
  let (relations, constraints) ← remaining.partitionM fun goal => do
    forallTelescopeReducing (← goal.getType) fun xs body =>
      pure (xs.size ≥ 2 && body == .sort 0)
  let next (goal : MVarId) : MetaM (Meta.Iterator (List MVarId)) := goal.withContext do
    let goalType ← instantiateMVars (← goal.getType)
    let hints ← hintDB.getUnify goalType
    -- Overloaded operations and their concrete definitions can have different
    -- index keys.
    let (aliases, _) ← hintDB.getMatchLiberal goalType
    let hints := (hints.toList ++ aliases.toList).eraseDups.toArray
    let hints := hints.insertionSort fun (n₁, p₁) (n₂, p₂) =>
      p₁ > p₂ || (p₁ == p₂ && n₁ == ``eq_proper_proxy && n₂ != ``eq_proper_proxy)
    let applyHint (name : Name) : MetaM (List MVarId) := do
      let .ok subgoals ← tryHyp goal (← mkConstWithFreshMVarLevels name) | failure
      -- Discharge supplied premises and, as in core solve_by_elim, known instances.
      subgoals.filterM fun subgoal =>
        try subgoal.assumption; pure false catch _ =>
          try subgoal.inferInstance; pure false catch _ => pure true
    let hintTactics := hints.toList.map fun (name, _) => applyHint name
    let locals ← getLocalHyps
    let localTactics := locals.toList.map fun hyp => goal.apply hyp
    let mut alternatives := [do goal.assumption; pure []]
    if ← relCmp goalType (← inferType proofRel) then
      alternatives := alternatives ++ [goal.apply proofRel]
    if ← relCmp goalType goalType then
      alternatives := alternatives ++ [goal.apply (← mkConstWithFreshMVarLevels ``Eq)]
    -- As in eauto, try closing facts before recursive resolution rules.
    alternatives := alternatives ++ hintTactics.map fun action => do
      let subgoals ← action
      unless subgoals.isEmpty do failure
      pure []
    alternatives := alternatives ++ [
      do (← goal.constructor { newGoals := .all }).forM MVarId.assumption; pure []]
    -- Rocq tries partial application and subrelation before generic normalization.
    if goalType.getAppFn.isConstOf ``Proper then
      let fn := goalType.getAppArgs.back!
      if fn.isApp && hints.any (fun hint => hint.1 == ``Reflexive_partial_app_morphism) then
        alternatives := alternatives ++ [applyHint ``Reflexive_partial_app_morphism]
      if hints.any (fun hint => hint.1 == ``subrelation_proper) && (← locals.anyM fun hyp => do
          let type ← inferType hyp
          pure (type.getAppFn.isConstOf ``Proper && type.getAppArgs.back! == fn)) then
        alternatives := alternatives ++ [applyHint ``subrelation_proper]
    alternatives := alternatives ++ [
      do goal.inferInstance; pure [],
      do goal.refl; pure [],
      do
        let (result, _) ← simpAll goal sc
        if result == some goal then failure else pure result.toList] ++ localTactics ++ [
      do pure [(← goal.intro1P).2],
      goal.constructor { newGoals := .all }] ++ hintTactics
    return (← Meta.Iterator.ofList alternatives).filterMapM fun action =>
      goal.withContext (observing? action)
  -- Bound unsuccessful branches without exhausting the enclosing proof's budget.
  let options ← getOptions
  let maxHeartbeats := synthInstance.maxHeartbeats.get options * 1000
  let saved ← saveState
  let some result ← tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context
      (fun ctx => { ctx with maxHeartbeats }) <| observing? do
        Lean.Meta.Tactic.Backtrack.backtrack { maxDepth := synthInstance.maxSize.get options }
          `Meta.Tactic.grewrite next (proxies ++ relations ++ constraints))
    (fun _ => do saved.restore; pure none)
    | return goals
  return result

def search (Ψ : List MVarId) (prf : Expr) (proofRel : Expr) (d : Option LocalDecl)
    (introducedFrom : Nat := 0) : TacticM Unit := do
  withTraceNode `Meta.Tactic.grewrite (fun _ => return m!"search") do
  let env ← getEnv
  let mut hintDB := dbEx.getState env
  -- See (https://github.com/coq/coq/pull/13969)[Coq]
  -- Outsource
  let rels := [(``Iff, 100), (``impl, 100), (``Eq, 75), (``flip, 25)]
  for (n, r) in rels do
    hintDB ← hintDB.insert (← mkAppM ``relation #[.sort 0]) ⟨n, r⟩
  let _ ← dfs Ψ hintDB proofRel
  let prf ← instantiateMVars prf
  let obligations ← (← getMVars prf).toList.filterM fun id =>
    return (← id.getDecl).index >= introducedFrom
  if let .some d := d then
    let goal ← getMainGoal
    let newExpr := Expr.app prf d.toExpr
    let (_, goal) ← goal.assertHypotheses #[{userName := d.userName, type := ← inferType newExpr, value := newExpr}]
    -- Check other APIs to preserve sequence (may me part of the Hypotheses APIs)
    let goal ← goal.tryClear d.fvarId
    let obligations ← obligations.filterM fun id => return !(← id.isAssignedOrDelayedAssigned)
    replaceMainGoal (goal :: obligations)
    logInfo "right-to-left RW!"
  else
    let goal ← getMainGoal
    let mut subgoals ← goal.apply (← instantiateMVars prf)
    subgoals ← tryTactic subgoals "unfold flip" (unfoldName ``flip)
    subgoals ← tryTactic subgoals "unfold impl" (unfoldName ``impl)
    subgoals ← tryTactic subgoals "unfold impl" (unfoldName ``all)
    let obligations ← obligations.filterM fun id => return !(← id.isAssignedOrDelayedAssigned)
    replaceMainGoal (subgoals ++ obligations).eraseDups
