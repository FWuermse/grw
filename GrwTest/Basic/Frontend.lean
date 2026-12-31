/-
  Copyright (c) 2026 Florian Würmseer. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Florian Würmseer
-/

import Grw.Tactic

namespace GrwTest.Basic.Frontend

-- Rule terms may be instantiated, reversed, or constructed inline.
example (f g : Nat → Nat) (h : ∀ n, f n = g n) : f 3 = g 3 := by
  grewrite [h 3]
  rfl

example (f g : Nat → Nat) (h : ∀ n, f n = g n) : g 4 = f 4 := by
  grewrite [← h 4]
  rfl

example (f g : Nat → Nat) (h : ∀ n, f n = g n) :
    f 3 + f 4 = g 3 + g 4 := by
  grewrite [(show f 3 = g 3 from h 3), h 4]
  rfl

example (a b : Nat) : a + b = b + a := by
  grewrite [Nat.add_comm a b]
  rfl

-- Constructed proof terms may introduce declarations in Lean's environment.
example (P : Nat → Prop) (a b : Nat) (c : Bool) (ht hf : a = b)
    (hp hq : P a) : P a := by
  grewrite [(match c with | true => ht | false => hf)] at hp hq ⊢
  guard_hyp hp : P b
  guard_hyp hq : P b
  guard_target = P b
  exact hp

-- A hole in the instantiated argument is inferred from the occurrence.
example (f g : Nat → Nat) (h : ∀ n, f n = g n) : f 3 = g 3 := by
  grewrite [h _]
  rfl

-- Explicit premise holes remain available as goals after the rewrite.
example (a b : Nat) (h : True → a = b) : a = b := by
  grewrite [h ?_]
  · rfl
  · trivial

example (P Q : Nat → Prop) (a b : Nat) (h : a = b)
    (hp : P a) (hq : Q a) (finish : P b → Q b → False) : False := by
  grewrite [h] at hp hq
  guard_hyp hp : P b
  guard_hyp hq : Q b
  exact finish hp hq

-- Each location independently instantiates a quantified rule.
example (P Q : Nat → Prop) (h : ∀ n, P n ↔ Q n)
    (hp : P 3) (hq : P 4) (finish : Q 3 → Q 4 → False) : False := by
  grewrite [h] at hp hq
  guard_hyp hp : Q 3
  guard_hyp hq : Q 4
  exact finish hp hq

example (P Q : Nat → Prop) (h : ∀ n, P n ↔ Q n)
    (hp : Q 2) (hq : Q 2) (finish : P 2 → P 2 → False) : False := by
  grewrite [← h 2] at hp hq
  guard_hyp hp : P 2
  guard_hyp hq : P 2
  exact finish hp hq

-- A location list may include the target.
example (P : Nat → Prop) (a b : Nat) (h : a = b) (hp : P a) : P a := by
  grewrite [h] at hp ⊢
  guard_hyp hp : P b
  guard_target = P b
  exact hp

-- Rules retain source order across all selected locations.
example (P Q R : Prop) (h₁ : P ↔ Q) (h₂ : Q ↔ R) (hp hq : P)
    (finish : R → R → False) : False := by
  grewrite [h₁, h₂] at hp hq
  guard_hyp hp : R
  guard_hyp hq : R
  exact finish hp hq

-- Wildcards ignore hypotheses without a matching occurrence.
example (P : Nat → Prop) (a b : Nat) (h : a = b) (hp hq : P a) : P a := by
  grewrite [h] at *
  guard_hyp hp : P b
  guard_hyp hq : P b
  guard_target = P b
  exact hp

-- Multiple replacements must refresh applied references to a rewritten lemma.
example (P Q R : Prop) (h : P ↔ Q) (rule : Nat → P) (finish : Q → R) : R := by
  grewrite [h] at rule
  grewrite [(show Q ↔ R from ⟨finish, fun _ => rule 0⟩)] at rule
  change Nat → R at rule
  guard_hyp rule : Nat → R
  exact rule 0

-- Rewriting the main goal preserves unrelated goals.
example (a b : Nat) (h : a = b) : a = b ∧ True := by
  constructor
  · grewrite [h]
    rfl
  · trivial

end GrwTest.Basic.Frontend
