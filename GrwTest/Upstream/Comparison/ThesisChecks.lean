/-
  Copyright (c) 2026 Florian Würmseer. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Florian Würmseer
-/

import Grw.Tactic
import Batteries.Tactic.OpenPrivate

open Lean Meta Elab Tactic
open private toHypInfo from Grw.Tactic

/-! Run directly with `lake env lean GrwTest/Upstream/Comparison/ThesisChecks.lean`.
These checks document the thesis review.
The generated skeletons may contain obligations. Every enclosing theorem is complete. -/

namespace GrwTest.Upstream.Comparison.ThesisChecks

universe u

-- Applying a related function requires the lifting Subrel obligation.
example {A B : Sort u} {R : relation (A → B)} {S : relation B}
    {f g : A → B} (h : R f g) (hs : Subrel R (pointwiseRelation A S))
    (a : A) : S (f a) (g a) := hs.subrelation h a

private def localExpr (name : String) : MetaM Expr :=
  return (← getLocalDeclFromUserName (Name.mkSimple name)).toExpr

private def checkRewritePair (original rule expectedPaper expectedOptimized : Expr) :
    MetaM Unit := do
  withoutModifyingState do
    let (_, relation, term, proof) ← _root_.Tactic.rew [] original 0 |>.run rule
    check proof
    unless ← isDefEq (← inferType proof) (mkApp2 relation original term) do
      throwError "Paper proof has the wrong type"
    unless ← isDefEq term expectedPaper do
      throwError "Unexpected Paper Rew result: {term}"
  withoutModifyingState do
    let info ← toHypInfo rule
    let (_, .success result) ← _root_.Tactic.subterm original none true 0 info
      | throwError "No optimized rewrite"
    check result.rewPrf
    unless ← isDefEq (← inferType result.rewPrf)
        (mkApp2 result.rewCar original result.rewTo) do
      throwError "Optimized proof has the wrong type"
    unless ← isDefEq result.rewTo expectedOptimized do
      throwError "Unexpected Optimized ORew result: {result.rewTo}"

-- Both generators independently instantiate quantified lemmas at each occurrence.
example (op : Nat → Nat → Nat) (f g : Nat → Nat) (a b : Nat)
    (h : ∀ x, f x = g x) : op (f a) (f b) = op (g a) (g b) := by
  run_tac withMainContext do
    let original := (← getMainTarget).getAppArgs[1]!
    let op ← localExpr "op"
    let f ← localExpr "f"
    let g ← localExpr "g"
    let a ← localExpr "a"
    let b ← localExpr "b"
    checkRewritePair original (← localExpr "h")
      (mkAppN op #[mkApp g a, mkApp g b])
      (mkAppN op #[mkApp g a, mkApp g b])
  simp only [h]

-- Both recursive sides of f (f a) can change under one monomorphic rule.
example {A : Type} (f g : A → A) (a : A) (h : f = g) :
    f (f a) = g (g a) := by
  rw [h]

-- Rewriting is not idempotent when the RHS contains a fresh matching occurrence.
example (f : Nat → Nat) (a : Nat) (h : a = f a) : a = a := by
  conv =>
    lhs
    rw [h]
  guard_target = (f a = a)
  conv =>
    lhs
    rw [h]
  guard_target = (f (f a) = a)
  simp only [← h]

-- The optimized traversal preserves the introduced RHS occurrence.
example (f : Nat → Nat) (k : (Nat → Nat) → (Nat → Nat)) (a : Nat)
    (h : f = k f) : f a = (k f) a := by
  run_tac withMainContext do
    let original := (← getMainTarget).getAppArgs[1]!
    let f ← localExpr "f"
    let k ← localExpr "k"
    let a ← localExpr "a"
    checkRewritePair original (← localExpr "h")
      (mkApp (mkApp k f) a)
      (mkApp (mkApp k f) a)
  exact congrArg (fun t => t a) h

end GrwTest.Upstream.Comparison.ThesisChecks
