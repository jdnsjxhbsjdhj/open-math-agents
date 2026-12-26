import Mathlib

/-!
# Falconer distance sets for arbitrary sets and a real-valued measurable continuum

Source: https://mathoverflow.net/questions/487354
Credit: @bUbUsHeD

The final question asks whether a real-valued measurable continuum implies the
displayed dimension statement. The parameter belongs to the interval [0,1)
from the discussion of Falconer's examples. The quantifiers range over all
subsets of Euclidean space.

The definition of real-valued measurability is Fremlin's, including
additivity for disjoint families of cardinality less than the continuum.
Reference: https://www1.essex.ac.uk/maths/people/fremlin/chap54.pdf#page=19
-/

open Set
open scoped Cardinal ENNReal NNReal

namespace OMA.S_mo_487354

/-- A probability on the power set of the reals witnessing the real-valued
measurability of the cardinality of the continuum. -/
def ContinuumRealValuedMeasurable : Prop :=
  ∃ μ : Set ℝ → ℝ≥0∞, μ ∅ = 0 ∧ μ univ = 1 ∧ (∀ x : ℝ, μ {x} = 0) ∧
    ∀ (I : Type) (A : I → Set ℝ), Cardinal.mk I < Cardinal.mk ℝ →
      Pairwise (fun i j ↦ Disjoint (A i) (A j)) →
      μ (⋃ i, A i) = ∑' i, μ (A i)

/-- Distances between all pairs of points of an arbitrary subset. -/
def distanceSet {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) : Set ℝ :=
  {r | ∃ x ∈ E, ∃ y ∈ E, dist x y = r}

theorem main : ContinuumRealValuedMeasurable →
    ∀ n : ℕ, 2 ≤ n → ∃ s : ℝ≥0, s < 1 ∧
      ∀ E : Set (EuclideanSpace ℝ (Fin n)),
        dimH E = (s : ℝ≥0∞) + ((n - 1 : ℕ) : ℝ≥0∞) →
        (s : ℝ≥0∞) < dimH (distanceSet E) := by
  sorry

end OMA.S_mo_487354
