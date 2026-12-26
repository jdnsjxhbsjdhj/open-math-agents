import Mathlib

namespace OMA.S_mo_125193

/- Every real-valued biadditive Dehn edge pairing killing the straight angle and continuous in angle vanishes. Consequently all convergent sequences of its finite edge sums have limit zero, even with varying edge counts. This obstruction concerns continuous scalar detectors only. It does not settle limits in the algebraic tensor product or geometric restrictions on approximants. -/

open Filter Topology

theorem main : ∀ (D : ℝ →+ ℝ →+ ℝ), (∀ l, D l Real.pi = 0) →
    (∀ l, Continuous (D l)) →
    (∀ l θ, D l θ = 0) ∧
    ∀ (m : ℕ → ℕ) (length angle : ℕ → ℕ → ℝ) (L : ℝ),
      Tendsto (fun n => ∑ i ∈ Finset.range (m n), D (length n i) (angle n i))
        atTop (𝓝 L) → L = 0 := by
  sorry

end OMA.S_mo_125193
