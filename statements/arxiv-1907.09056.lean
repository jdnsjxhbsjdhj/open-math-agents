import Mathlib

/-!
# The quadratic boundary approximation has no ellipsoidal radial profile

Tetu Makino, *A Remark on the Matter-Vacuum Matching Problem for Axisymmetric
Metrics Governed by the Einstein-Euler Equations*, Section 3, the calculation
comparing the quadratic approximation with an ellipsoid.
https://arxiv.org/abs/1907.09056

For a nonzero rotation parameter, the displayed quadratic approximation to
the boundary cannot coincide at all latitudes with the radial profile of a
centered, axisymmetric ellipsoid.
-/

namespace OMA.S_arxiv_1907_09056

theorem main :
    ∀ (a c₀ c₁ c₂ b : ℝ), 0 < a → 0 < c₂ → b ≠ 0 →
      ¬ ∃ a₀ a₁ : ℝ, 0 < a₀ ∧ -1 < a₁ ∧
        ∀ ζ ∈ Set.Icc (-1 : ℝ) 1,
          a * (c₀ + (c₁ - c₂ * ζ ^ 2) * b) = a₀ / Real.sqrt (1 + a₁ * ζ ^ 2) := by
  sorry

end OMA.S_arxiv_1907_09056
