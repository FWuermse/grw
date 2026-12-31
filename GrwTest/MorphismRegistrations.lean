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

-- Rocq's equality-based div/mod/pow registrations are covered by congruence.
example (a b n : Nat) (h : a = b) : (a / n) ^ 2 % n = (b / n) ^ 2 % n := by
  grewrite [h]
  rfl

end GrwTest.MorphismRegistrations
