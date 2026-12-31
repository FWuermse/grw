/-
  Copyright (c) 2026 Florian Würmseer. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Florian Würmseer
-/

/-
Adaptations of MathlibTest/Tactic/GRewrite.lean.
Copyright (c) 2023 Sebastian Zimmer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Upstream authors: Sebastian Zimmer, Mario Carneiro, Heather Macbeth, Jovan Gerbscheid
Source: https://github.com/leanprover-community/mathlib4/blob/8925ce551b37bcbbcbae8d83fd7e2cbf1fed6f5f/MathlibTest/Tactic/GRewrite.lean
These collected cases permit sorry.
-/
import Grw.Tactic

namespace GrwTest.Upstream.Mathlib

/-! inequalities: monotonicity, direction, side conditions, and instantiation. -/

theorem inequalityChain (a b c : Nat) (h₁ : a ≤ b) (h₂ : b ≤ c) :
    a + 5 ≤ c + 6 := by
  grewrite [h₁, h₂]
  all_goals sorry

theorem greaterThanNotation (a b c : Nat) (h₁ : a ≤ b) (h₂ : b ≤ c) :
    c + 6 > a + 5 := by
  grewrite [h₁, h₂]
  all_goals sorry

theorem reverseInequality (a b c : Nat) (h : c ≤ b) (finish : a + 5 ≤ c + 6) :
    a + 5 ≤ b + 6 := by
  grewrite [← h]
  all_goals sorry

theorem reverseStrictGoal (a b c : Nat) (h : c ≤ b) (finish : a + 5 < c + 6) :
    a + 5 < b + 6 := by
  grewrite [← h]
  all_goals sorry

-- Upstream strengthens the rewritten hypothesis from ≤ to <.
theorem strictHypothesis (a b c d e : Nat) (h₁ : a + e ≤ b + e)
    (h₂ : b < c) (h₃ : c ≤ d) : a + e < d + e := by
  grewrite [h₂, h₃] at h₁
  all_goals sorry

-- Rocq independently instantiates the lemma at each matching occurrence.
theorem quantifiedOccurrences (f g : Nat → Nat) (a b : Nat)
    (h : ∀ x, f x ≤ g x) (finish : g a + g b ≤ 5) : f a + f b ≤ 5 := by
  grewrite [h]
  grewrite [h]
  all_goals sorry

theorem multiplicationPositive (a b : Nat) (h : a ≤ b) : a * 5 ≤ b * 5 := by
  grewrite [h]
  all_goals sorry

theorem multiplicationSign (a b c : Int) (h : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  grewrite [h]
  all_goals sorry

-- The sign obligation should remain when it is not present in the context.
theorem multiplicationSideGoal (a b c : Int) (h : a ≤ b) :
    0 ≤ c → a * c ≤ b * c := by
  grewrite [h]
  all_goals sorry

-- Upstream rewrites 2*x < z into 2*y ≤ z using x < y.
theorem strictnessChange (x y z : Int) (h : x < y) (finish : 2 * y ≤ z) :
    2 * x < z := by
  grewrite [h]
  all_goals sorry

theorem inequalityHypothesis (x y a : Nat) (h : x ≤ y) (hx : a ≤ 3 * x) :
    a ≤ 3 * y := by
  grewrite [h] at hx
  all_goals sorry

/-! subsets and nontransitive_grw_lemmas.
Use predicates as sets, without adding a mathlib dependency. -/

abbrev PredSet (A : Type u) := A → Prop
def subset {A : Type u} (X Y : PredSet A) := ∀ a, X a → Y a
def union {A : Type u} (X Y : PredSet A) : PredSet A := fun a => X a ∨ Y a
def inter {A : Type u} (X Y : PredSet A) : PredSet A := fun a => X a ∧ Y a
def nonempty {A : Type u} (X : PredSet A) := ∃ a, X a
def boundedAbove (X : PredSet Nat) := ∃ b, ∀ a, X a → a ≤ b

theorem membershipChain {A : Type} (X Y Z : PredSet A) (a : A)
    (h₁ : subset X Y) (h₂ : subset Y Z) (ha : X a) : Z a := by
  grewrite [h₁] at ha
  grewrite [h₂] at ha
  all_goals sorry

theorem subsetUnion {A : Type} (X Y Z W : PredSet A)
    (h : subset W Y) (finish : subset X (union W Z)) : subset X (union Y Z) := by
  grewrite [← h]
  all_goals sorry

theorem intersectionNonempty {A : Type} (X Y Z : PredSet A)
    (h : subset X Y) (finish : nonempty (inter X Z)) : nonempty (inter Y Z) := by
  grewrite [← h]
  all_goals sorry

theorem boundedSubset (X Y : PredSet Nat) (h : subset X Y)
    (finish : boundedAbove Y) : boundedAbove X := by
  grewrite [h]
  all_goals sorry

theorem boundedIntersection (X Y Z : PredSet Nat) (h : subset X Y)
    (finish : boundedAbove (inter Y Z)) : boundedAbove (inter X Z) := by
  grewrite [h]
  all_goals sorry

/-! modeq and dvd: relations other than equality or order. -/

def modEq (n : Nat) : relation Nat := fun a b => a % n = b % n
def divides : relation Nat := fun a b => ∃ k, b = a * k

theorem modularPolynomial (n : Nat) (h : modEq 3 n 1) :
    modEq 3 (n ^ 3 + 7 * n) 2 := by
  grewrite [h]
  all_goals sorry

theorem modularHypothesis (a b : Nat) (h₁ : modEq 5 a 3)
    (h₂ : modEq 5 b (a ^ 2 + 1)) : modEq 5 (a ^ 2 + b ^ 2) 4 := by
  grewrite [h₁] at h₂
  grewrite [h₁]
  grewrite [h₂]
  all_goals sorry

theorem divisibility (a b c : Nat) (h₁ : divides a b)
    (h₂ : divides b (a ^ 2 * c)) : divides a (b ^ 2 * c) := by
  grewrite [h₁] at h₂
  grewrite [h₁]
  all_goals sorry

/-! Equality rewriting in hypotheses and repeated quantified occurrences. -/

theorem predicateHypothesis (P : Nat → Prop) (a a' : Nat)
    (h₁ : P (a + 1)) (h₂ : a = a') : P (a' + 1) := by
  grewrite [h₂] at h₁
  all_goals sorry

-- Mathlib fixes the first instantiation.
theorem repeatedQuantifiedPattern (f g : Nat → Nat) (x y z : Nat)
    (h : ∀ t, f t = g t) (finish : 2 * g x * g y * g x ≤ z) :
    2 * f x * f y * f x ≤ z := by
  grewrite [h]
  grewrite [h]
  all_goals sorry

/-! apply_rw: express implication explicitly with this repo's `impl` relation. -/

theorem implicationGoal (p q : Prop) (h : impl p q) (hp : p) : q := by
  grewrite [← h]
  all_goals sorry

theorem implicationHypothesis (p q r : Prop) (h : impl p q) (hq : impl q r) :
    impl p r := by
  grewrite [← h] at hq
  all_goals sorry

theorem implicationRepeated (p q : Prop) (h : impl p q) (hp : p ∧ p) : q ∧ q := by
  grewrite [← h]
  all_goals sorry

theorem implicationNested (p q : Prop) (h : impl p q)
    (hp : (False ∧ p) ∧ p) : (False ∧ q) ∧ q := by
  grewrite [← h]
  all_goals sorry

/-! syntheticOpaque metavariables, metadata, and transparency. -/

theorem syntheticMetavariable : ∃ n : Nat, n < 2 := by
  have h : 1 < 2 := by decide
  refine ⟨?_, ?_⟩
  on_goal 2 => grewrite [← h]
  all_goals sorry

theorem annotatedLemma (a b : Nat) (h : Nat → no_index (a ≤ b)) : a ≤ b := by
  grewrite [h]
  all_goals sorry

def double (x : Int) := x + x

theorem definitionallyEqualMatch (h : double (double 2) ≤ 10) : double 4 ≤ 20 := by
  grewrite [h]
  all_goals sorry

-- Mathlib's head-index check rejects this.
theorem differentHeadMatch (h : double 2 ≤ 10) : (4 : Int) ≤ 20 := by
  grewrite [h]
  all_goals sorry

/-! binders: closed patterns, bound variables, and independent scopes. -/

theorem quantifiedPredicate (P Q : Nat → Prop) (h : ∀ x, P x ↔ Q x)
    (finish : ∀ x, Q x) : ∀ x, P x := by
  grewrite [h]
  all_goals sorry

theorem closedPatternUnderBinder (P Q : Prop) (h : P ↔ Q)
    (finish : ∀ n : Nat, Q ∧ n = n) : ∀ n : Nat, P ∧ n = n := by
  grewrite [h]
  all_goals sorry

theorem independentBinderScopes (P Q : Nat → Prop) (h : ∀ x, P x ↔ Q x)
    (finish : (∀ x, Q x) ∧ (∀ y, Q y)) : (∀ x, P x) ∧ (∀ y, P y) := by
  grewrite [h]
  all_goals sorry

/-! cache: large untouched branches beside the selected rewrite. -/

theorem largeAddition (a b c d e f g h i j k : Nat) (rule : 0 ≤ 1)
    (finish : a + b + c + d + e + f + g + h + i + j + k ≤ 0) :
    a + b + c + d + e + f + g + h + i + j + k ≤ 1 := by
  grewrite [← rule]
  all_goals sorry

theorem largeMultiplication (a b c d e f g h i j k : Nat) (rule : 0 ≤ 1)
    (finish : a * b * c * d * e * f * g * h * i * j * k ≤ 0) :
    a * b * c * d * e * f * g * h * i * j * k ≤ 1 := by
  grewrite [← rule]
  all_goals sorry

/-! strict: mixed strict/non-strict chains and reversed notation. -/

theorem strictThenWeak (a b c : Nat) (h₁ : a < b) (h₂ : b ≤ c) : a < c := by
  grewrite [h₁, h₂]
  all_goals sorry

theorem weakThenStrict (a b c : Nat) (h₁ : a ≤ b) (h₂ : b < c) : a < c := by
  grewrite [h₁, h₂]
  all_goals sorry

theorem reverseStrictChain (a b c : Nat) (h₁ : a < b) (h₂ : b ≤ c) : a < c := by
  grewrite [← h₂, ← h₁]
  all_goals sorry

theorem strictAsWeak (a b c : Nat) (h₁ : a < b) (h₂ : b < c) : a ≤ c := by
  grewrite [h₁, h₂]
  all_goals sorry

theorem reversedStrictNotation (a b c : Nat) (h₁ : a < b) (h₂ : b ≤ c) : c > a := by
  grewrite [h₁, h₂]
  all_goals sorry

/-! badGCongrLemma: a morphism with an unrelated unsynthesizable instance. -/

def myId : Nat → Nat := id

section ExtraInstance

-- Scoped to this example so it does not affect the rest of the collection.
@[local grw]
theorem myIdProper (A : Type) [LE A] : Proper (Nat.le ⟹ Nat.le) myId :=
  ⟨fun _ _ h => h⟩

theorem unrelatedInstance (a b : Nat) (h : a ≤ b) : myId a ≤ myId b := by
  grewrite [h]
  all_goals sorry

end ExtraInstance

end GrwTest.Upstream.Mathlib
