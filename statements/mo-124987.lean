import Mathlib

/-!
Source: https://mathoverflow.net/questions/124987
Credit: @Kay0k1

Finite holonomy selection for a compactified space of normalized obstruction directions. Continuous real tests separating every point, including limiting directions at reducibles, yield a finite family with a uniform gap stable under perturbations. Compactness and separation remain gauge-theoretic hypotheses.
-/

namespace OMA.S_mo_124987

theorem main :
  ∀ (X I : Type) [TopologicalSpace X] (K : Set X), IsCompact K → K.Nonempty →
    ∀ f : I → X → ℝ, (∀ i, Continuous (f i)) → (∀ x ∈ K, ∃ i, f i x ≠ 0) →
    ∃ (s : Finset I) (ε : ℝ), 0 < ε ∧ ∀ g : I → X → ℝ,
      (∀ i ∈ s, ∀ x ∈ K, |g i x - f i x| ≤ ε) →
      ∀ x ∈ K, ∃ i ∈ s, ε < |g i x| := by
  sorry

end OMA.S_mo_124987
