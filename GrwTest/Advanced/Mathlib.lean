/-
  Copyright (c) 2026 Florian Würmseer. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Florian Würmseer
-/

import Grw.Tactic

/-! Verified differences from mathlib grw at
8925ce551b37bcbbcbae8d83fd7e2cbf1fed6f5f. Different-head matches fail in
both default and +useKAbstract modes.
Quantified instances are a one-call advantage: mathlib can use another call.
The independent-binder example fails with the standard imports used in the
comparison, including with -useRewrite. Every proof here is complete. -/

namespace GrwTest.Advanced.Mathlib

-- Adapted from MathlibTest/Tactic/GRewrite.lean.
def double (x : Int) := x + x

theorem differentHeadMatch (h : double 2 ≤ 10) : (4 : Int) ≤ 20 := by
  grewrite [h]
  exact (by decide : (10 : Int) ≤ 20)

def twice (n : Nat) := n + n

theorem differentHeadPattern (a b : Nat) (h : twice a ≤ b) :
    (a + a) + 1 ≤ b + 1 := by
  grewrite [h]
  exact Nat.le_refl _

-- Mathlib requires grw [h, h] for these two distinct instantiations.
theorem independentInstances (f g : Nat → Nat) (a b : Nat)
    (h : ∀ n, f n ≤ g n) : f a + f b ≤ g a + g b := by
  grewrite [h]
  exact Nat.le_refl _

-- Adapted from the collected mathlib cases.
theorem independentBinderScopes (P Q : Nat → Prop) (h : ∀ x, P x ↔ Q x)
    (finish : (∀ x, Q x) ∧ (∀ y, Q y)) : (∀ x, P x) ∧ (∀ y, P y) := by
  grewrite [h]
  exact finish

end GrwTest.Advanced.Mathlib
