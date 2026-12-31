/-
  Copyright (c) 2026 Florian Würmseer. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Florian Würmseer
-/

import Grw.Tactic

/-! Rewrites through arbitrary locally supplied relations. The linked mathlib
grw rejects a relation whose head is a local variable, including with
+useKAbstract. These tests close every generated constraint.
Mathlib comparison: 8925ce551b37bcbbcbae8d83fd7e2cbf1fed6f5f. -/

namespace GrwTest.Advanced.Relations

-- Local Proper instances supply the morphisms without global registrations.
theorem localRelation {A : Type} (R : relation A) (f : A → A) (P : A → Prop)
    [Equiv R] [Proper (R ⟹ R) f] [Proper (R ⟹ Iff) P]
    (x y : A) (h : R x y) (finish : P (f y)) : P (f x) := by
  grewrite [h]
  exact finish

-- A local subrelation fact lifts a relation on functions to their applications.
theorem functionHead (f g : Nat → Nat) (S : relation (Nat → Nat))
    (h : S f g) (lift : Subrel S (pointwiseRelation Nat Eq)) : f 0 = g 0 := by
  grewrite [h]
  rfl

end GrwTest.Advanced.Relations
