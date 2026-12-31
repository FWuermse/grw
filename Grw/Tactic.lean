/-
  Copyright (c) 2025 Florian Würmseer. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Florian Würmseer
-/

import Lean.Elab.Tactic
import Lean.Elab.Term
import Grw.Attribute
import Grw.Morphism
import Grw.PaperTactic
import Grw.ProofSearch
import Batteries

/-!
Constraint generation follows Sozeau, *A New Look at Generalized Rewriting
in Type Theory* (2009), Sub/AppSub, pp. 51–54 and §3.3, pp. 57–58:
https://jfr.unibo.it/article/download/1574/1077
Relation signatures and morphisms also follow Castéran & Sozeau,
*A gentle introduction to type classes and relations in Coq* (2012):
https://www.labri.fr/perso/casteran/CoqArt/TypeClassesTut/typeclassestut.pdf
Shared-index dependent lifting extends the displayed nondependent AppSub rule.
-/

open Lean
open Lean.Meta
open Lean.Elab.Tactic
open Lean.Elab.Term
open Attribute

namespace Tactic

/--
The result of a rewrite.

`rewCar` is the carrier relation.
`rewMVars` are constraints that result throughout the algorithm.
-/
structure RewriteResultInfo where
  rewCar : Expr
  rewFrom : Expr
  rewTo : Expr
  rewPrf : Expr
  rewMVars : List Expr
  deriving BEq, Repr

/--
Information about the lemma used in a rewrite (e.g. `h` for `grewrite [h]`).

`prf` applies the lemma to fresh parameters, recorded in `holes`. Its type is
`rel c1 c2`, with both endpoints in `car`. `source` retains the uninstantiated
lemma.
-/
structure HypInfo where
  prf : Expr
  car : Expr
  rel : Expr
  sort : Bool -- Even required? Does it matter in Lean?
  c1 : Expr -- Lhs of rel
  c2 : Expr -- Rhs of rel
  holes : List MVarId
  source : Expr -- Uninstantiated theorem, refreshed at every occurrence.
  relationLCtx : LocalContext
  relationInstances : LocalInstances

private def toHypInfo (term : Expr) : MetaM HypInfo := do
  let T := (← inferType term).cleanupAnnotations
  let (exprs, _, body) ← forallMetaTelescope T
  let .app (.app r lhs) rhs := body.consumeMData
    | throwError "The given rewrite hypothesis {term}:{T} must be of the form ∀ Φs, R αs t u."
  let car ← inferType lhs
  unless ← isDefEq (← inferType rhs) car do
    throwError "The rewrite relation must have the same carrier on both sides"
  pure ⟨mkAppN term exprs, car, r, lhs.isSort, lhs, rhs,
    exprs.toList.map Expr.mvarId!, term, ← getLCtx, ← getLocalInstances⟩


/--
`id` is when we don't rewrite because no subterm can't be unified (ATOM or binary APP).
`success` successful subterm rewrite.
-/
inductive RewriteResult where
  | id
  | success (r : RewriteResultInfo)
  deriving Inhabited

abbrev RWM  := ReaderT HypInfo MetaM <| List MVarId × RewriteResult

private def srep : Nat → String
  | n => n.fold (fun _ _ s => s ++ "  ") ""

/-- Sozeau (2009), §3.3, pp. 57–58: instantiate the lemma independently
at each occurrence. Lean's depth scope keeps target metavariables rigid. -/
private def unify (t : Expr) (l2r : Bool) : RWM := do
  let source := (← read).source
  let some matched ← commitWhenSome? (m := MetaM) do withNewMCtxDepth do
    let source ← if let .const name _ := source then mkConstWithFreshMVarLevels name else pure source
    let ρ ← toHypInfo source
    let lhs := if l2r then ρ.c1 else ρ.c2
    unless ← isDefEq lhs t do return none
    return some (← abstractMVars ρ.prf)
    | return ([], .id)
  let (holes, _, prf) ← openAbstractMVarsResult matched
  let .app (.app rel lhs) rhs := (← inferType prf).consumeMData
    | throwError "Instantiating the rewrite lemma changed its relation"
  return ([], .success ⟨rel, t, if l2r then rhs else lhs, prf, holes.toList⟩)

/--
Sozeau (2009), Sub/AppSub, pp. 51–54: retain the coercion obligation
when the generated relation differs from the enclosing relation. Explicit
endpoints keep the directed proof free of additional inference holes.
-/
private def subrelInference (p : Expr) (r : Expr) (desiredRel : Expr)
    (lhs? rhs? : Option Expr := none) : MetaM (Expr × Expr × List MVarId) := do
  if r == desiredRel then
    pure (p, desiredRel, [])
  else
    let constraint ← mkFreshExprMVar <| ← mkAppM ``Subrel #[r, desiredRel]
    let prf ← mkAppOptM ``Subrel.subrelation #[none, r, desiredRel, constraint, lhs?, rhs?, p]
    pure (prf, desiredRel, [constraint.mvarId!])

private structure ApplicationSignature where
  signature : Expr
  argumentRelations : Array (Option Expr)
  resultRelation : Expr
  constraints : List MVarId

/-- Build the AppSub signature (Sozeau 2009, pp. 51–54). The displayed rule
assumes nondependent arrows. Shared dependent indices extend it with the
existing forall_relation from Coq's Morphisms library. Relation families are allocated outside their indices. -/
private partial def applicationSignature (type : Expr) (args : Array Expr)
    (rewrites : Array RewriteResult) (desiredRel : Option Expr) (pointwise : Bool)
    (ρ : HypInfo) : MetaM ApplicationSignature := do
  let outer ← read
  let rec build (type : Expr) (index : Nat) (indices values : Array Expr) :
      MetaM ApplicationSignature := do
    let freshRelation (domain : Expr) : MetaM (Expr × Expr × MVarId) := do
      let familyType ← instantiateMVars (← mkForallFVars indices (← mkAppM ``relation #[domain]))
      let family ← if ← MetavarContext.isWellFormed ρ.relationLCtx familyType then
          mkFreshExprMVarAt ρ.relationLCtx ρ.relationInstances familyType
        else mkFreshExprMVarAt outer.lctx outer.localInstances familyType
      return (mkAppN family indices, mkAppN family values, family.mvarId!)
    if index == args.size then
      if let some rel := desiredRel then
        if ← commitWhen (isDefEq (← inferType rel) (← mkAppM ``relation #[type])) then
          return ⟨rel, #[], rel, []⟩
      let (rel, actual, id) ← freshRelation type
      return ⟨rel, #[], actual, [id]⟩
    let .forallE n domain body bi ← whnf type
      | throwError "Expected a function in application rewriting"
    if body.hasLooseBVar 0 then
      if rewrites[index]! matches .success _ then
        throwError "Cannot rewrite a dependent argument without transporting subsequent arguments"
      return ← withLocalDecl n bi domain fun x => do
        let rest ← build (body.instantiate1 x) (index + 1) (indices.push x) (values.push args[index]!)
        let signature ← mkAppM ``forall_relation #[← mkLambdaFVars #[x] rest.signature]
        return { rest with signature, argumentRelations := #[none] ++ rest.argumentRelations }
    let rest ← build body (index + 1) indices values
    if pointwise then
      let signature ← mkAppM ``pointwiseRelation #[domain, rest.signature]
      return { rest with signature, argumentRelations := #[none] ++ rest.argumentRelations }
    let (rel, actual, constraints) ← match rewrites[index]! with
      | .success rewrite => do
        if indices.isEmpty || (← commitWhen (isDefEq (← inferType rewrite.rewCar)
            (← mkAppM ``relation #[domain]))) then
          pure (rewrite.rewCar, rewrite.rewCar, ([] : List MVarId))
        else
          let (rel, actual, id) ← freshRelation domain
          pure (rel, actual, [id])
      | .id => do
        let (rel, actual, id) ← freshRelation domain
        pure (rel, actual, [id])
    let signature ← mkAppM ``respectful #[rel, rest.signature]
    return { rest with
      signature := signature
      argumentRelations := #[some actual] ++ rest.argumentRelations
      constraints := constraints ++ rest.constraints }
  build type 0 #[] #[]

/-- Close generated obligations before leaving a binder. Close type dependencies
first and remember their replacements, so each hole remains shared and no
local variable escapes through a metavariable declaration. -/
private partial def closeBinderConstraints (x : Expr) (outer : Meta.Context)
    (constraints : List MVarId) (result : RewriteResultInfo) :
    MetaM (List MVarId × List Expr) := do
  let rec close (id : MVarId) : StateT (Std.HashMap MVarId MVarId) MetaM MVarId := do
    if let some closed := (← get).get? id then return closed
    if ← id.isAssignedOrDelayedAssigned then return id
    let decl ← id.getDecl
    unless decl.lctx.contains x.fvarId! do return id
    for dependency in ← getMVars (← instantiateMVars decl.type) do
      discard <| close dependency
    let type ← mkForallFVars #[x] (← instantiateMVars decl.type)
    let closed ← mkFreshExprMVarAt outer.lctx outer.localInstances type
    id.assign (mkApp closed x)
    modify (·.insert id closed.mvarId!)
    return closed.mvarId!
  let ruleIds ← result.rewMVars.flatMapM fun e => return (← getMVars e).toList
  let action : StateT (Std.HashMap MVarId MVarId) MetaM Unit := do
    for id in constraints ++ ruleIds ++ (← getMVars result.rewPrf).toList do
      discard <| close id
  let (_, closed) ← action.run {}
  let mut constraints := constraints.map fun id => closed.getD id id
  for (id, replacement) in closed.toList do
    unless ruleIds.contains id || constraints.contains replacement do
      constraints := constraints ++ [replacement]
  return (constraints.eraseDups, ruleIds.map fun id => mkMVar (closed.getD id id))

/-- Lean's match compiler can include unused dependent proof discriminants.
For a Boolean match, expose the equivalent conditional and certify that step
by cases, so equality rewriting does not change those hidden proof types. -/
private def normalizeBoolMatcher (t : Expr) : MetaM (Expr × Option Expr) := do
  let some matcher ← matchMatcherApp? t | return (t, none)
  let some discr := matcher.discrs[0]? | return (t, none)
  unless discr.isFVar && (← isDefEq (← inferType discr) (mkConst ``Bool)) do
    return (t, none)
  unless ← (matcher.discrs.extract 1 matcher.discrs.size).allM isProof do
    return (t, none)
  let type ← inferType t
  if type.containsFVar discr.fvarId! then return (t, none)
  let some result ← observing? (m := MetaM) do
    let yes ← whnf (t.replace fun e => if e == discr then some (mkConst ``Bool.true) else none)
    let no ← whnf (t.replace fun e => if e == discr then some (mkConst ``Bool.false) else none)
    let condition ← mkEq discr (mkConst ``Bool.true)
    let decision ← synthInstance (mkApp (mkConst ``Decidable) condition)
    let normalized ← mkAppOptM ``ite #[some type, some condition, some decision, some yes, some no]
    let goal ← mkFreshExprMVar (← mkEq t normalized)
    for branch in ← goal.mvarId!.cases discr.fvarId! do
      branch.mvarId.refl
    return (normalized, some (← instantiateMVars goal))
    | return (t, none)
  return result

/-- Rocq falls back to one Leibniz rewrite inside primitive match expressions.
The conversion to equality remains an obligation. -/
private def rewriteMatcher (t : Expr) (l2r : Bool) : RWM := do
  let ρ ← read
  let outer ← (read : MetaM Meta.Context)
  let (subject, normalization?) ← normalizeBoolMatcher t
  let found ← IO.mkRef (none : Option (List MVarId × RewriteResultInfo))
  forEachExpr' subject fun candidate => do
    if (← found.get).isSome then return false
    let escaped (e : Expr) := e.hasLooseBVars || (e.find? fun e =>
      match e with
      | .fvar id => !outer.lctx.contains id
      | _ => false).isSome
    if escaped candidate || escaped (← inferType candidate) then return true
    let attempt ← commitWhenSome? (m := MetaM) do
      let (_, .success result) ← withLCtx outer.lctx outer.localInstances <| unify candidate l2r ρ
        | return none
      let eq ← mkAppOptM ``Eq #[some (← inferType candidate)]
      let lhs := if l2r then candidate else result.rewTo
      let rhs := if l2r then result.rewTo else candidate
      try
        let (equality, _, constraints) ← withLCtx outer.lctx outer.localInstances <|
          subrelInference result.rewPrf result.rewCar eq lhs rhs
        let goal ← mkFreshExprMVar (mkConst ``True)
        let rewritten ← goal.mvarId!.rewrite subject equality (!l2r) { occs := .pos [1] }
        let proof ← match normalization? with
          | none => pure rewritten.eqProof
          | some normalization => mkEqTrans normalization rewritten.eqProof
        let proof ← if l2r then pure proof else mkEqSymm proof
        let relation ← mkAppOptM ``Eq #[some (← inferType t)]
        return some (constraints, RewriteResultInfo.mk relation t rewritten.eNew proof result.rewMVars)
      catch ex =>
        trace[Meta.Tactic.grewrite] "Primitive rewrite of {candidate} failed: {ex.toMessageData}"
        return none
    let some result := attempt | return true
    found.set (some result)
    return false
  if let some (constraints, result) ← found.get then return (constraints, .success result)
  return ([], .id)

/-- Traverse original occurrences and return a directed proof skeleton with
all generated constraints. Replacements are never visited again. -/
partial def subterm (t : Expr) (desiredRel : Option Expr) (l2r : Bool) (depth : Nat) : RWM := do
  let assignedHead := t.getAppFn.isMVar
  let t ← instantiateMVars t
  let t := if assignedHead then t.headBeta else t
  withTraceNode `Meta.Tactic.grewrite (fun _ => return m!"{srep depth}subterm ({t})") do
  let ρ ← read
  if let (constraints, .success result) ← unify t l2r ρ then
    return (constraints, .success result)
  match t with
  | .mdata _ body => subterm body desiredRel l2r depth
  | .letE _ _ value body _ => subterm (body.instantiate1 value) desiredRel l2r depth
  | .app .. => do
    let conditional := t.getAppFn.isConstOf ``ite || t.getAppFn.isConstOf ``dite ||
      t.getAppFn.isConstOf ``cond
    if conditional || (← isMatcherApp t) then return ← rewriteMatcher t l2r ρ
    let mut fn := t.getAppFn
    let originalArgs := t.getAppArgs
    let mut head := RewriteResult.id
    let mut offset := 0
    -- Visit original partial applications, longest first, as binary traversal does.
    for index in [:originalArgs.size] do
      let count := originalArgs.size - index - 1
      let originalPrefix := mkAppN t.getAppFn (originalArgs.extract 0 count)
      if let (_, .success result) ← unify originalPrefix l2r ρ then
        fn := originalPrefix
        offset := count
        head := .success result
        break
    let args := originalArgs.extract offset originalArgs.size
    let mut prefixId := head matches .id
    let mut start := 0
    let mut type ← inferType fn
    let mut arguments := #[]
    for index in [:args.size] do
      let .forallE _ domain body _ ← whnf type
        | throwError "Expected a function in application rewriting"
      let argumentRel ← mkFreshExprMVar <| ← mkAppM ``relation #[domain]
      let (constraints, rewrite) ← subterm args[index]! argumentRel l2r (depth + 1) ρ
      if body.hasLooseBVar 0 && (rewrite matches .success _) then
        throwError "Cannot rewrite a dependent argument without transporting subsequent arguments"
      type := body.instantiate1 args[index]!
      if prefixId && (rewrite matches .id) then
        fn := mkApp fn args[index]!
        start := index + 1
      else
        prefixId := false
        arguments := arguments.push (constraints, rewrite)
    if prefixId then return ([], .id)
    let args := args.extract start args.size
    let rewrites := arguments.map Prod.snd
    let pointwise := (head matches .success _) && rewrites.all (· matches .id)
    let expected := if head matches .success _ then none else desiredRel
    let info ← applicationSignature (← inferType fn) args rewrites expected pointwise ρ
    let mut Ψ := []
    let mut rewMVars := []
    let (u, p, proper?) ← match head with
      | .id => do
        let proper ← mkFreshExprMVar <| ← mkAppM ``Proper #[info.signature, fn]
        pure (fn, ← mkAppOptM ``Proper.proper #[none, none, none, proper], some proper.mvarId!)
      | .success rewrite => do
        if pointwise then Ψ := Ψ ++ info.constraints
        let sub ← mkFreshExprMVar <| ← mkAppM ``Subrel #[rewrite.rewCar, info.signature]
        Ψ := Ψ ++ [sub.mvarId!]
        let lhs := if l2r then fn else rewrite.rewTo
        let rhs := if l2r then rewrite.rewTo else fn
        let proof ← mkAppOptM ``Subrel.subrelation
          #[none, rewrite.rewCar, info.signature, sub, lhs, rhs, rewrite.rewPrf]
        rewMVars := rewrite.rewMVars
        pure (rewrite.rewTo, proof, none)
    let mut u := u
    let mut prfArgs := #[]
    for index in [:args.size] do
      Ψ := Ψ ++ arguments[index]!.1
      let old := args[index]!
      match info.argumentRelations[index]! with
      | none =>
        prfArgs := prfArgs.push old
        u := mkApp u old
      | some rel => do
        if let .mvar id := rel.getAppFn then do
          if info.constraints.contains id && !Ψ.contains id then
            Ψ := Ψ ++ [id]
        let (replacement, argProof) ← match rewrites[index]! with
          | .id => do
            let proxy ← mkFreshExprMVar <| ← mkAppM ``ProperProxy #[rel, old]
            Ψ := Ψ ++ [proxy.mvarId!]
            pure (old, ← mkAppOptM ``ProperProxy.proxy #[none, none, none, proxy])
          | .success rewrite => do
            let lhs := if l2r then old else rewrite.rewTo
            let rhs := if l2r then rewrite.rewTo else old
            let (converted, _, extra) ← subrelInference rewrite.rewPrf rewrite.rewCar rel lhs rhs
            Ψ := Ψ ++ extra
            rewMVars := rewMVars ++ rewrite.rewMVars
            pure (rewrite.rewTo, converted)
        prfArgs := prfArgs ++ (if l2r then #[old, replacement, argProof] else #[replacement, old, argProof])
        u := mkApp u replacement
    for id in info.constraints do
      unless Ψ.contains id do Ψ := Ψ ++ [id]
    if info.resultRelation.isMVar && !Ψ.contains info.resultRelation.mvarId! then
      Ψ := Ψ ++ [info.resultRelation.mvarId!]
    if let some proper := proper? then Ψ := Ψ ++ [proper]
    return (Ψ.eraseDups, .success
      ⟨info.resultRelation, t, u, mkAppN p prfArgs, rewMVars⟩)
  | .lam n domain body bi => do
    let outer ← (read : MetaM Meta.Context)
    withLocalDecl n bi domain fun x => do
      let body := body.instantiate1 x
      let bodyType ← inferType body
      let expected ← if bodyType.containsFVar x.fvarId! then pure none else do
        let rel ← mkFreshExprMVarAt outer.lctx outer.localInstances (← mkAppM ``relation #[bodyType])
        pure (some rel)
      let (constraints, .success result) ← subterm body expected l2r (depth + 1) ρ
        | return ([], .id)
      let (constraints, ruleGoals) ← closeBinderConstraints x outer constraints result
      let rel ← instantiateMVars result.rewCar
      let rel ← if rel.containsFVar x.fvarId! then
          mkAppM ``forall_relation #[← mkLambdaFVars #[x] rel]
        else mkAppM ``pointwiseRelation #[domain, rel]
      let replacement ← mkLambdaFVars #[x] (← instantiateMVars result.rewTo)
      let proof ← mkLambdaFVars #[x] (← instantiateMVars result.rewPrf)
      return (constraints, .success ⟨rel, t, replacement, proof, ruleGoals⟩)
  | .forallE n domain body bi => do
    if let some (domain, range) := t.arrow? then
      if (← isProp domain) && (← isProp range) then
        let reified := mkApp2 (mkConst ``impl) domain range
        let (constraints, .success result) ← subterm reified desiredRel l2r (depth + 1) ρ
          | return ([], .id)
        let .app (.app _ domain') range' := result.rewTo
          | throwError "Rewriting implication changed its outer constructor"
        return (constraints, .success { result with rewFrom := t, rewTo := ← mkArrow domain' range' })
    unless ← isProp t do return ([], .id)
    let reified ← mkAppM ``all #[domain, .lam n domain body bi]
    let (constraints, .success result) ← subterm reified desiredRel l2r (depth + 1) ρ
      | return ([], .id)
    let predicate := result.rewTo.getAppArgs.back!
    let replacement ← withLocalDecl n bi domain fun x => do
      mkForallFVars #[x] (← whnf (mkApp predicate x))
    return (constraints, .success { result with rewFrom := t, rewTo := replacement })
  | _ => return ([], .id)

declare_syntax_cat rw
syntax ("←")? ident : rw

declare_syntax_cat rewrite
syntax "grewrite" "[" rw,+ "]" ("at" ident)? : rewrite

def algorithm (ps : TSyntax `rewrite) : TacticM Unit := withMainContext do
  withTraceNode `Meta.Tactic.grewrite (fun _ => return m!"algorithm") do
  let (ps, id) ← match ps with
  | `(rewrite| grewrite [$ps:rw,*] at $id:ident) => pure (ps, .some id.getId)
  | `(rewrite| grewrite [$ps:rw,*]) => pure (ps, Option.none)
  | _ => throwError "Unsupported syntax"
  let lctx ← getLCtx
  -- Confirm all passed lemmas are in the local context
  let mut args : List (Expr × Name × Bool × TSyntax `rw) := []
  let mut location : Option LocalDecl := none
  for ps' in lctx do
    if let .some id := id then
      if ps'.userName == id then
      location := ps'
  for p in ps.getElems do
    let (id, l2r) ← match p with
    | `(rw|← $i:ident) => do pure (i.getId, false)
    | `(rw|$i:ident) => do pure (i.getId, true)
    | s => throwError m!"syntax {s} is invalid."
    let ld := lctx.findDecl? fun ld => if ld.userName == id then .some ld else Option.none
    if let .some ld := ld then
      args := args.insert (ld.toExpr, ld.userName, l2r, p)
    else
      let expr ← mkConstWithFreshMVarLevels id
      args := args.insert (expr, id, l2r, p)
  for (expr, name, l2r, stx) in args do
    let goal ← getMainGoal
    let goalType ← match location with
    | none => do goal.getType
    | some l => do inferType l.toExpr
    let ρ ← toHypInfo expr
    let desired : Expr ← match (location, l2r) with
    | (none, true) => do mkAppM ``flip #[mkConst ``impl]
    | (some _, true) => do pure <| Lean.mkConst ``impl
    | (none, false) => do pure <| Lean.mkConst ``impl
    | (some _, false) => do mkAppM ``flip #[mkConst ``impl]
    let (Ψ, res) ← subterm goalType desired l2r 0 ρ
    match res with
    | .id => logWarningAt stx m!"Nothing to rewrite for {name}."
    | .success ⟨r, _, _, p, _subgoals⟩ =>
      -- TODO: set subgoals
      let (p, _, Ψ') ← subrelInference p r desired
      let Ψ := Ψ' ++ Ψ
      withTraceNode `Meta.Tactic.grewrite (fun _ => return m!"constraints") do
        trace[Meta.Tactic.grewrite]m!"{← Ψ.mapM (·.getType)}"
      withTraceNode `Meta.Tactic.grewrite (fun _ => return m!"proof") do
        trace[Meta.Tactic.grewrite]m!"{p}"
      search Ψ p ρ.rel location

elab rw:rewrite : tactic =>
  algorithm rw

declare_syntax_cat grw_assert
syntax "assert_constraints" "[" rw,+ "]" ("at" ident)? : grw_assert

/-
This function just mimics the rewrite algorithm and compares the output of the constraint generation algorithm with the provided constraints `ts`.
-/
private def assertConstraints (ps : TSyntax `grw_assert) (ts : Syntax.TSepArray `term ",") : TacticM Unit := withMainContext do
  withTraceNode `Meta.Tactic.grewrite (fun _ => return m!"algorithm") do
  let (ps, id) ← match ps with
  | `(grw_assert| assert_constraints [$ps:rw,*] at $id:ident) => pure (ps, .some id.getId)
  | `(grw_assert| assert_constraints [$ps:rw,*]) => pure (ps, Option.none)
  | _ => throwError "Unsupported syntax"
  let lctx ← getLCtx
  -- Confirm all passed lemmas are in the local context
  let mut args : List (Expr × Name × Bool × TSyntax `rw) := []
  let mut location : Option LocalDecl := none
  for ps' in lctx do
    if let .some id := id then
      if ps'.userName == id then
      location := ps'
  for p in ps.getElems do
    let (id, l2r) ← match p with
    | `(rw|← $i:ident) => do pure (i.getId, false)
    | `(rw|$i:ident) => do pure (i.getId, true)
    | s => throwError m!"syntax {s} is invalid."
    let ld := lctx.findDecl? fun ld => if ld.userName == id then .some ld else Option.none
    if let .some ld := ld then
      args := args.insert (ld.toExpr, ld.userName, l2r, p)
    else
      let expr ← mkConstWithFreshMVarLevels id
      args := args.insert (expr, id, l2r, p)
  for (expr, name, l2r, stx) in args do
    let goal ← getMainGoal
    let goalType ← match location with
    | none => do goal.getType
    | some l => do inferType l.toExpr
    let ρ ← toHypInfo expr
    let desired : Expr ← match (location, l2r) with
    | (none, true) => do mkAppM ``flip #[mkConst ``impl]
    | (some _, true) => do pure <| Lean.mkConst ``impl
    | (none, false) => do pure <| Lean.mkConst ``impl
    | (some _, false) => do mkAppM ``flip #[mkConst ``impl]
    let (Ψ, res) ← subterm goalType desired l2r 0 ρ
    match res with
    | .id => logWarningAt stx m!"Nothing to rewrite for {name}."
    | .success ⟨r, _, _, p, _subgoals⟩ =>
      -- TODO: set subgoals
      let (p, _, Ψ') ← subrelInference p r desired
      let Ψ := Ψ' ++ Ψ
      let ts ← ts.getElems.mapM (fun t => do Elab.Tactic.elabTerm t.raw none)
      let Ψ ← Ψ.mapM (fun e => do e.getType)
      for (e, i) in Ψ.zipIdx do
        if ← isDefEq e <| ts.get! i then
          continue
        else
          throwError "Constraints don't match at idx: {i}, {e} ≠ {ts.get! i}"
      -- Check if p can be applied
      if let some l := location then
        let _ ← withoutModifyingState do
          let newExpr := Expr.app p l.toExpr
          let (_, goal) ← goal.assertHypotheses #[{userName := l.userName, type := ← inferType newExpr, value := newExpr}]
          -- Check other APIs to preserve sequence (may me part of the Hypotheses APIs)
          let goal ← goal.tryClear l.fvarId
          replaceMainGoal [goal]
      else
        let _ ← withoutModifyingState do
          let _ ← goal.apply p
          -- TODO: maybe check resulting type of first goal with some given "expected" type

elab rw:grw_assert t:term,+ ";": tactic =>
  assertConstraints rw t

end Tactic
