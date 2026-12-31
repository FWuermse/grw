/-
  Copyright (c) 2026 Florian Würmseer. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Florian Würmseer
-/

import Grw.Tactic

/-! Complete proof corresponding to the paired Rocq constructor/predicate trace. -/

namespace GrwTest.RocqParity.ProofSearch

example {A : Type} (R : relation A) (add : Nat → A → A) (P : A → Prop)
    [Equiv R] [Proper (Eq ⟹ R ⟹ R) add] [Proper (R ⟹ Iff) P]
    (n : Nat) (x y : A) (h : R x y) (finish : P (add n y)) : P (add n x) := by
  grewrite [h]
  exact finish

end GrwTest.RocqParity.ProofSearch
