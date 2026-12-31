/-
  Copyright (c) 2026 Florian Würmseer. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Florian Würmseer
-/

import Grw.Morphism

/-!
Order morphisms built from Lean core's counterparts of Rocq's PeanoNat/BinInt
order lemmas. Their equality-based *_wd registrations are covered by the
generic equality morphisms in Grw.Morphism.
-/

namespace Grw.Arithmetic

@[grw, instance]
theorem nat_le_reflexive : Reflexive Nat.le := ⟨Nat.le_refl⟩

@[grw, instance]
theorem nat_le_transitive : Transitive Nat.le := ⟨fun _ _ _ => Nat.le_trans⟩

@[grw, instance]
theorem nat_lt_transitive : Transitive Nat.lt := ⟨fun _ _ _ => Nat.lt_trans⟩

@[grw]
theorem nat_succ_morphism : Proper (Nat.le ⟹ Nat.le) Nat.succ :=
  ⟨fun _ _ h => Nat.succ_le_succ h⟩

@[grw]
theorem nat_pred_morphism : Proper (Nat.le ⟹ Nat.le) Nat.pred :=
  ⟨fun _ _ h => Nat.pred_le_pred h⟩

@[grw]
theorem nat_add_morphism : Proper (Nat.le ⟹ Nat.le ⟹ Nat.le) Nat.add :=
  ⟨fun _ _ hx _ _ hy => Nat.add_le_add hx hy⟩

@[grw]
theorem nat_add_le_eq_morphism : Proper (Nat.le ⟹ Eq ⟹ Nat.le) Nat.add := by
  constructor
  intro x x' hx y y' hy
  cases hy
  exact Nat.add_le_add_right hx y

@[grw]
theorem nat_add_eq_le_morphism : Proper (Eq ⟹ Nat.le ⟹ Nat.le) Nat.add := by
  constructor
  intro x x' hx y y' hy
  cases hx
  exact Nat.add_le_add_left hy x

@[grw]
theorem nat_mul_morphism : Proper (Nat.le ⟹ Nat.le ⟹ Nat.le) Nat.mul :=
  ⟨fun _ _ hx _ _ hy => Nat.mul_le_mul hx hy⟩

@[grw]
theorem nat_mul_le_eq_morphism : Proper (Nat.le ⟹ Eq ⟹ Nat.le) Nat.mul := by
  constructor
  intro x x' hx y y' hy
  cases hy
  exact Nat.mul_le_mul_right y hx

@[grw]
theorem nat_mul_eq_le_morphism : Proper (Eq ⟹ Nat.le ⟹ Nat.le) Nat.mul := by
  constructor
  intro x x' hx y y' hy
  cases hx
  exact Nat.mul_le_mul_left x hy

@[grw]
theorem nat_add_lt_morphism : Proper (Nat.lt ⟹ Nat.lt ⟹ Nat.lt) Nat.add :=
  ⟨fun _ _ hx _ _ hy => Nat.add_lt_add hx hy⟩

@[grw]
theorem nat_add_lt_eq_morphism : Proper (Nat.lt ⟹ Eq ⟹ Nat.lt) Nat.add := by
  constructor
  intro x x' hx y y' hy
  cases hy
  exact Nat.add_lt_add_right hx y

@[grw]
theorem nat_add_eq_lt_morphism : Proper (Eq ⟹ Nat.lt ⟹ Nat.lt) Nat.add := by
  constructor
  intro x x' hx y y' hy
  cases hx
  exact Nat.add_lt_add_left hy x

@[grw]
theorem nat_pow_morphism : Proper (Nat.le ⟹ Eq ⟹ Nat.le) Nat.pow := by
  constructor
  intro x x' hx n n' hn
  cases hn
  exact Nat.pow_le_pow_of_le_left hx n

@[grw]
theorem nat_mul_lt_morphism (c : Nat) (hc : 0 < c) :
    Proper (Nat.lt ⟹ Nat.lt) (Nat.mul c) :=
  ⟨fun _ _ h => Nat.mul_lt_mul_of_pos_left h hc⟩

@[grw, instance]
theorem int_le_reflexive : Reflexive Int.le := ⟨Int.le_refl⟩

@[grw, instance]
theorem int_le_transitive : Transitive Int.le := ⟨fun _ _ _ => Int.le_trans⟩

@[grw, instance]
theorem int_lt_transitive : Transitive Int.lt := ⟨fun _ _ _ => Int.lt_trans⟩

-- Native instance search indexes overloaded order notation separately from Int.le/lt.
instance : Reflexive ((· ≤ ·) : relation Int) := int_le_reflexive
instance : Transitive ((· ≤ ·) : relation Int) := int_le_transitive
instance : Transitive ((· < ·) : relation Int) := int_lt_transitive

@[grw]
theorem int_add_morphism : Proper (Int.le ⟹ Int.le ⟹ Int.le) Int.add :=
  ⟨fun _ _ hx _ _ hy => Int.add_le_add hx hy⟩

@[grw]
theorem int_add_le_eq_morphism : Proper (Int.le ⟹ Eq ⟹ Int.le) Int.add := by
  constructor
  intro x x' hx y y' hy
  cases hy
  exact Int.add_le_add_right hx y

@[grw]
theorem int_add_eq_le_morphism : Proper (Eq ⟹ Int.le ⟹ Int.le) Int.add := by
  constructor
  intro x x' hx y y' hy
  cases hx
  exact Int.add_le_add_left hy x

@[grw]
theorem int_add_lt_morphism : Proper (Int.lt ⟹ Int.lt ⟹ Int.lt) Int.add :=
  ⟨fun _ _ hx _ _ hy => Int.add_lt_add hx hy⟩

@[grw]
theorem int_add_lt_eq_morphism : Proper (Int.lt ⟹ Eq ⟹ Int.lt) Int.add := by
  constructor
  intro x x' hx y y' hy
  cases hy
  exact Int.add_lt_add_right hx y

@[grw]
theorem int_add_eq_lt_morphism : Proper (Eq ⟹ Int.lt ⟹ Int.lt) Int.add := by
  constructor
  intro x x' hx y y' hy
  cases hx
  exact Int.add_lt_add_left hy x

/-- Multiplication preserves order with a fixed nonnegative coefficient. -/
@[grw]
theorem int_mul_morphism (c : Int) (hc : 0 ≤ c) :
    Proper (Int.le ⟹ Int.le) (Int.mul c) :=
  ⟨fun _ _ h => Int.mul_le_mul_of_nonneg_left h hc⟩

@[grw]
theorem int_mul_lt_morphism (c : Int) (hc : 0 < c) :
    Proper (Int.lt ⟹ Int.lt) (Int.mul c) :=
  ⟨fun _ _ h => Int.mul_lt_mul_of_pos_left h hc⟩

end Grw.Arithmetic
