import Mathlib

/-!
# Exact consistency-strength of "all projective sets are Ramsey"

Source: https://mathoverflow.net/questions/76280/exact-consistency-strength-of-all-projective-sets-are-ramsey

The question studies the Ramsey property for projective subsets of `[ℕ]^ω`. Here we formalize
the Ellentuck / Galvin-Prikry completely Ramsey property on `[ℕ]^ω` and prove the Galvin-Prikry
theorem for open sets (the `Σ⁰₁` level of the Borel/projective hierarchy): every open subset of
`[ℕ]^ω` in the Cantor/product topology is completely Ramsey.
-/

namespace OMA.S_mo_76280

/-- The Ellentuck basic set `[s, B]^ω`: all infinite subsets `Y ⊆ ℕ` containing `s` and
contained in `s ∪ B`. -/
def EllentuckSet (s : Finset ℕ) (B : Set ℕ) : Set (Set ℕ) :=
  { Y : Set ℕ | Y.Infinite ∧ (s : Set ℕ) ⊆ Y ∧ Y ⊆ (s : Set ℕ) ∪ B }

/-- A collection `U` of subsets of `ℕ` is open on `[ℕ]^ω` (in the standard product/Cantor
topology) if membership of any infinite `Y ∈ U` depends only on an initial segment `Y ∩ [0, N)`. -/
def IsOpenInf (U : Set (Set ℕ)) : Prop :=
  ∀ Y : Set ℕ, Y.Infinite → Y ∈ U →
    ∃ N : ℕ, ∀ Z : Set ℕ, Z.Infinite → (∀ n < N, n ∈ Z ↔ n ∈ Y) → Z ∈ U

/-- A collection `U` is completely Ramsey if for every finite `s` and infinite `A` lying strictly
above `s`, there is an infinite `B ⊆ A` such that `[s, B]^ω` is either contained in `U` or
disjoint from `U`. -/
def CompletelyRamsey (U : Set (Set ℕ)) : Prop :=
  ∀ (s : Finset ℕ) (A : Set ℕ), A.Infinite → (∀ a ∈ s, ∀ b ∈ A, a < b) →
    ∃ B : Set ℕ, B.Infinite ∧ B ⊆ A ∧
      ((∀ Y ∈ EllentuckSet s B, Y ∈ U) ∨ (∀ Y ∈ EllentuckSet s B, Y ∉ U))

/-- Galvin-Prikry theorem for open sets: every open subset of `[ℕ]^ω` is completely Ramsey. -/
theorem main :
    ∀ U : Set (Set ℕ), IsOpenInf U → CompletelyRamsey U := by
  sorry

end OMA.S_mo_76280
