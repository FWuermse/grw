/-
  Copyright (c) 2026 Florian Würmseer. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Florian Würmseer
-/

import Grw.Tactic

/-!
Assertions accompanying the upstream collection. These check observable rewrite
results and constraint generation with completed proofs.
The connective cases extend Rocq's setoid tests. See the adjacent README for sources.
-/

namespace GrwTest.Upstream.Edges

set_option linter.unusedVariables false

theorem directIff (P Q : Prop) (h : P ↔ Q) (finish : Q) : P := by
  have hs : Subrel Iff (flip impl) := ⟨fun h => h.mpr⟩
  grewrite [h]
  guard_target = Q
  exact finish
  all_goals first | exact hs | exact hs.subrelation

theorem reverseIff (P Q : Prop) (h : P ↔ Q) (finish : P) : Q := by
  have hs : Subrel Iff impl := ⟨fun h => h.mp⟩
  grewrite [← h]
  guard_target = P
  exact finish
  all_goals first | exact hs | exact hs.subrelation

theorem hypothesisIff (P Q : Prop) (h : P ↔ Q) (hp : P) : Q := by
  have hs : Subrel Iff impl := ⟨fun h => h.mp⟩
  grewrite [h] at hp
  exact hp
  all_goals first | exact hs | exact hs.subrelation

theorem repeatedOccurrences (P Q : Prop) (h : P ↔ Q) (finish : Q ∧ Q) :
    P ∧ P := by
  grewrite [h]
  guard_target = (Q ∧ Q)
  exact finish

theorem contravariantConnective (P Q : Prop) (h : P ↔ Q) : P → Q := by
  grewrite [h]
  guard_target = (Q → Q)
  exact id

-- A lemma list is processed in source order.
theorem sequentialChain (P Q R : Prop) (h₁ : P ↔ Q) (h₂ : Q ↔ R)
    (finish : R) : P := by
  have hs : Subrel Iff (flip impl) := ⟨fun h => h.mpr⟩
  grewrite [h₁, h₂]
  guard_target = R
  exact finish
  all_goals first | exact hs | exact hs.subrelation

-- A missing occurrence is a warning in this repo (mathlib raises an error).
/-- warning: Nothing to rewrite for h. -/
#guard_msgs in
theorem missingOccurrence (P Q : Prop) (h : P ↔ Q) : True := by
  grewrite [h]
  guard_target = True
  trivial

-- A proof of a proposition is not automatically a binary rewrite relation.
theorem invalidRule (h : True) : True := by
  fail_if_success grewrite [h]
  trivial

-- Top-level relation-to-implication coercion is an explicit obligation.
theorem topLevelConstraint (r : relation Prop) (P Q : Prop)
    (h : r P Q) (finish : P) : P := by
  assert_constraints [h] (Subrel r (flip impl));
  exact finish

-- Repeated arguments share the supplied relation, without proxy obligations.
theorem repeatedArgumentConstraint {A : Type} (r : relation A)
    (F : A → A → Prop) (a b : A) (h : r a b) (finish : F a a) : F a a := by
  assert_constraints [h] (Proper (r ⟹ r ⟹ flip impl) F);
  exact finish

-- An unchanged trailing argument needs its own relation and reflexivity proxy.
theorem unchangedArgumentConstraint {A B : Type} (r : relation A)
    (F : A → B → Prop) (a a' : A) (b : B) (h : r a a')
    (finish : F a b) : F a b := by
  assert_constraints [h]
    (relation B),
    (ProperProxy ?s b),
    (Proper (r ⟹ ?s ⟹ flip impl) F);
  exact finish

-- Unlike the trailing argument, an unchanged prefix is partially applied.
theorem unchangedPrefixConstraint {A B : Type} (r : relation B)
    (F : A → B → Prop) (a : A) (b b' : B) (h : r b b')
    (finish : F a b) : F a b := by
  assert_constraints [h] (Proper (r ⟹ flip impl) (F a));
  exact finish

end GrwTest.Upstream.Edges
