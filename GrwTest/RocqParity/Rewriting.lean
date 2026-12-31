/-
  Copyright (c) 2026 Florian Würmseer. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Florian Würmseer
-/

/-
Adaptations of Rocq's generalized rewriting tests.
Source: https://github.com/rocq-prover/rocq/tree/3e800caf0b3145ea62d022de123cf5a8ecde45dc/test-suite/success
These collected cases permit sorry.
-/
import Grw.Tactic

namespace GrwTest.RocqParity.Rewriting

/-! `setoid_test.v`: test_rewrite, delta conversion, and rewriting under binders. -/

section Sets

variable {S : Type} {same : relation S} {add : Nat → S → S} {P : S → Prop}
variable [Equiv same] [Proper (Eq ⟹ same ⟹ same) add] [Proper (same ⟹ Iff) P]

-- test_rewrite: a non-Leibniz relation beneath a constructor and a predicate.
theorem constructorPredicate (a : Nat) (s t : S) (h : same s t)
    (finish : P (add a t)) : P (add a s) := by
  grewrite [h]
  all_goals sorry

-- The same example in a hypothesis, where implication points forwards.
theorem constructorHypothesis (a : Nat) (s t : S) (h : same s t)
    (hp : P (add a s)) : P (add a t) := by
  grewrite [h] at hp
  all_goals sorry

-- test_rewrite alternates forward and reverse rewriting five times.
theorem alternatingDirections (a : Nat) (s t : S) (h : same s t)
    (finish : P (add a s)) : P (add a t) := by
  grewrite [← h]
  grewrite [h]
  grewrite [← h]
  grewrite [h]
  grewrite [← h]
  all_goals sorry

end Sets

def domainId (A : Type) := A
def aliasEq (A : Type) : relation (domainId A) := Eq
def aliasId (A : Type) (x : A) := x

theorem deltaConvertedDomain {A : Type} (x y : domainId A)
    (h : aliasEq A x y) : aliasId A x = aliasId A y := by
  grewrite [h]
  all_goals sorry

-- Nicolas Tabareau's example: matching a quantified lemma below nested lambdas.
theorem nestedLambdaUnification (f : Prop → Prop) (Q : (Nat → Prop) → Prop)
    (h : ∀ p : Nat → Prop, Q (fun x => f (p x)) ↔ True) (p : Nat → Prop) :
    Q (fun x => f (Q (fun _ : Nat => f (p x)))) ↔ True := by
  grewrite [h]
  all_goals sorry

-- The function-space fallback at the end of setoid_test.v.
def functionEq (f g : Nat → Bool) := ∀ n, f n = g n

theorem functionApplication (f g : Nat → Bool) (h : functionEq f g) :
    f 0 = g 0 := by
  grewrite [h]
  all_goals sorry

/-! `setoid_test2.v`: test1–test8, several relations and morphisms. -/

section Morphisms

variable {A B C : Type} {r r' : relation A} {s : relation B} {t : relation C}
variable {f : A → Nat → B} {g : A → B → Nat}
variable [Equiv r] [Equiv r'] [Equiv s]
variable [Proper (r ⟹ Eq ⟹ s) f] [Proper (r ⟹ s ⟹ Eq) g]

theorem relationToRelation (x y : A) (h : r x y) : s (f x 0) (f y 0) := by
  grewrite [h]
  all_goals sorry

-- test2: rewriting two arguments with distinct relations.
theorem twoRelations (x x' : A) (y y' : B) (hx : r x x') (hy : s y y')
    (P : Nat → Prop) (finish : P (g x' y')) : P (g x y) := by
  grewrite [hx]
  grewrite [hy]
  all_goals sorry

-- test3: an ordinary function surrounding a generalized morphism.
theorem ordinaryFunctionOutside (x x' : A) (y y' : B) (hx : r x x')
    (hy : s y y') (P : Nat → Prop) (finish : P (Nat.succ (g x' y'))) :
    P (Nat.succ (g x y)) := by
  grewrite [hx]
  grewrite [hy]
  all_goals sorry

-- test4: the outer relation is Leibniz equality.
theorem equalityOutside (x x' : A) (y y' : B) (hx : r x x') (hy : s y y') :
    Nat.succ (g x y) = Nat.succ (g x' y') := by
  grewrite [hx]
  grewrite [hy]
  all_goals sorry

-- test6: heterogeneous carriers connected through an intermediate equality.
theorem heterogeneousChain (u : A → Bool) (v : Bool → B) (P : B → Prop)
    [Proper (r ⟹ Eq) u] [Proper (Eq ⟹ s) v] [Proper (s ⟹ Iff) P]
    (x x' : A) (h : r x x') (finish : P (v (u x'))) : P (v (u x)) := by
  grewrite [h]
  all_goals sorry

-- test7: one occurrence in a predicate, another in a different branch.
theorem nonlinearBranches (u : A → B) (P : B → Prop)
    [Proper (r ⟹ s) u] [Proper (s ⟹ Iff) P]
    (x x' : A) (y : B) (h : r x x') (finish : P (u x')) :
    P (u x) ∧ Nat.succ (g x y) = Nat.succ (g x' y) := by
  grewrite [h]
  all_goals sorry

-- test8: a composition crossing two generalized relation boundaries.
theorem composedMorphisms (u : B → C) (v : C → B)
    [Proper (s ⟹ t) u] [Proper (t ⟹ s) v]
    (x x' : B) (h : s x x') : s (v (u x)) (v (u x')) := by
  grewrite [h]
  all_goals sorry

-- Two setoids on the same carrier and two signatures for the same function.
theorem alternateSignature (u : A → B) [Proper (r ⟹ s) u]
    [Proper (r' ⟹ s) u] (x y : A) (h : r' x y) : s (u x) (u y) := by
  grewrite [h]
  all_goals sorry

-- Duplicate compatible morphisms should not change the resulting expression.
theorem duplicateMorphisms (u : A → B)
    (p₁ p₂ : Proper (r ⟹ s) u) (x y : A) (h : r x y) : s (u x) (u y) := by
  letI := p₁
  letI := p₂
  grewrite [h]
  all_goals sorry

end Morphisms

/-! `setoid_test_function_space.v`: `three`, extensional function equality. -/

theorem shiftedFunction (K : (Nat → Nat) → Prop)
    [Proper (pointwiseRelation Nat Eq ⟹ Iff) K]
    (n : Nat) (a : Nat → Nat)
    (h : pointwiseRelation Nat Eq a (fun m => a (n + m))) (ha : K a) :
    K (fun m => a (n + m)) := by
  grewrite [← h]
  all_goals sorry

/-! `setoid_unif.v`: eager metavariable substitution through a record projection. -/

structure Container (A : Type) where
  values : List A
  tag : Unit

def emptyContainer : Container Unit := ⟨[], ()⟩

theorem eagerMetavariables (contains : {A : Type} → A → List A → Prop)
    (h : ∀ (A : Type) (x : A), contains x ([] : List A) ↔ False) (x : Unit) :
    ¬ contains x emptyContainer.values := by
  grewrite [h]
  all_goals sorry

/-! `setoid_rewrite_proj.v`: Test1 and Test2 (primitive and indexed projections). -/

structure Box where
  value : Nat

structure IndexedBox (n : Nat) where
  value : Nat

theorem projection (a b : Box) (h : a = b) : a.value = b.value := by
  grewrite [h]
  all_goals sorry

theorem indexedProjection (n : Nat) (a b : IndexedBox n) (h : a = b) :
    a.value = b.value := by
  grewrite [h]
  all_goals sorry

/-! `rewrite_forall_relation.v`: dependent arguments following the rewritten one. -/

theorem dependentArguments (K : Nat → Nat → Nat → Type)
    (T : Nat → (n₁ n₂ n₃ : Nat) → K n₁ n₂ n₃ → Prop)
    (compat : ∀ i j, i ≤ j → ∀ n₁ n₂ n₃ k, T i n₁ n₂ n₃ k → T j n₁ n₂ n₃ k)
    (i j : Nat) (h : i ≤ j) (n₁ n₂ n₃ : Nat) (k : K n₁ n₂ n₃)
    (finish : T i n₁ n₂ n₃ k) : T j n₁ n₂ n₃ k := by
  grewrite [← h]
  all_goals sorry

/-! `setoid_rewrite_case_univs.v`: a universe-polymorphic relation inside a match. -/

universe u

theorem matchBranches {A : Type u} (r : relation A) (a b : A) (h : r a b)
    (P : A → Prop) [Proper (r ⟹ Iff) P] (c : Bool) (finish : P b) :
    P (match c with | true => a | false => b) := by
  grewrite [h]
  all_goals sorry

-- Companion case: both branches contain the same rewrite pattern.
theorem repeatedMatchBranches {A : Type u} (r : relation A) (a b : A) (h : r a b)
    (P : A → Prop) [Proper (r ⟹ Iff) P] (c : Bool) (finish : P b) :
    P (match c with | true => a | false => a) := by
  grewrite [h]
  all_goals sorry

end GrwTest.RocqParity.Rewriting
