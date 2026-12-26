import Mathlib

/-!
# Lifting weights from the cohomology of a dg algebra to the dg algebra

Source: https://mathoverflow.net/questions/168643

Question 2 of the post concerns a dg algebra E whose cohomology is the Ext algebra of a sheaf complex. The Frobenius, or Hodge
theory, gives a weight grading on the cohomology, and the post asks to lift this grading to E, because of the
applications to formality in the style of Deligne, Griffiths, Morgan and Sullivan. This file treats the algebraic part of
the question in the pure case, in which the cohomology in degree i has weight i.

`main` states:
1. if the weight grading lifts to E, then E is formal, that is, connected to its cohomology by quasi-isomorphisms of dg
   algebras E ← B → B/J, where B/J has zero differential;
2. a lift does not always exist: over every field there is a dg algebra of dimension 5 such that the weight grading on
   its cohomology, with weight i in degree i, does not lift to the dg algebra.
So a lift is not a formal consequence of the grading on cohomology, and has to use the geometric origin of E.
-/

namespace OMA.S_mo_168643

universe u v

variable {K : Type u} [Field K] {E : Type v} [Ring E] [Algebra K E]

/-- `E` with the grading `𝒜` and the differential `d` is a (cohomologically graded, associative) dg algebra. -/
def IsDGA (𝒜 : ℤ → Submodule K E) (d : E →ₗ[K] E) : Prop :=
  Nonempty (GradedAlgebra 𝒜) ∧ (∀ x, d (d x) = 0) ∧ (∀ i, ∀ x ∈ 𝒜 i, d x ∈ 𝒜 (i + 1)) ∧
    ∀ i, ∀ x ∈ 𝒜 i, ∀ y, d (x * y) = d x * y + i.negOnePow • (x * d y)

/-- A lift of the pure weight grading to `E`: a second grading of the algebra, by weights, compatible with the degree
and preserved by `d`, such that the cohomology in degree i has weight i. Here `𝒢 (i, w)` is the part of degree i and weight w. -/
def PureLift (𝒜 : ℤ → Submodule K E) (d : E →ₗ[K] E) (𝒢 : ℤ × ℤ → Submodule K E) : Prop :=
  Nonempty (GradedAlgebra 𝒢) ∧ (∀ i w, 𝒢 (i, w) ≤ 𝒜 i) ∧ (∀ i w, ∀ x ∈ 𝒢 (i, w), d x ∈ 𝒢 (i + 1, w)) ∧
    ∀ i w, w ≠ i → ∀ x ∈ 𝒢 (i, w), d x = 0 → ∃ y, d y = x

/-- `E` is formal: there are a graded subalgebra `B` closed under `d` and a graded ideal `J` of `B`, with `d B ⊆ J`, such that
the inclusion B → E and the projection B → B/J are quasi-isomorphisms (for the second one: `J` is acyclic). -/
def Formal (𝒜 : ℤ → Submodule K E) (d : E →ₗ[K] E) : Prop :=
  ∃ (B : Subalgebra K E) (J : Submodule K E),
    (∀ x ∈ J, x ∈ B) ∧ (∀ x ∈ J, ∀ b ∈ B, x * b ∈ J ∧ b * x ∈ J) ∧
    (∀ b ∈ B, b ∈ ⨆ i, B.toSubmodule ⊓ 𝒜 i) ∧ (∀ x ∈ J, x ∈ ⨆ i, J ⊓ 𝒜 i) ∧
    (∀ b ∈ B, d b ∈ J) ∧
    (∀ x, d x = 0 → ∃ b ∈ B, d b = 0 ∧ ∃ y, x - b = d y) ∧ (∀ b ∈ B, (∃ y, d y = b) → ∃ c ∈ B, d c = b) ∧
    (∀ x ∈ J, d x = 0 → ∃ y ∈ J, d y = x)

theorem main :
    -- 1. a lift of the pure weights implies formality
    (∀ (K : Type u) [Field K] (E : Type v) [Ring E] [Algebra K E] (𝒜 : ℤ → Submodule K E) (d : E →ₗ[K] E)
      (𝒢 : ℤ × ℤ → Submodule K E), IsDGA 𝒜 d → PureLift 𝒜 d 𝒢 → Formal 𝒜 d) ∧
    -- 2. a lift does not always exist
    (∀ (K : Type u) [Field K], ∃ (E : Type u) (_ : Ring E) (_ : Algebra K E) (𝒜 : ℤ → Submodule K E) (d : E →ₗ[K] E),
      Module.finrank K E = 5 ∧ IsDGA 𝒜 d ∧ ¬ ∃ 𝒢 : ℤ × ℤ → Submodule K E, PureLift 𝒜 d 𝒢) := by
  sorry

end OMA.S_mo_168643
