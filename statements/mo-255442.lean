import Mathlib

/- Obstruction to the one-sided Poisson analogy in equation (4). For every nonreal unit phase z the half-weighted Abel sum tends to a nonzero value away from the comb. This computes the regularized kernel only, without a distributional limit or the general Voronoi formula. -/
namespace OMA.S_mo_255442

theorem main : ∀ (z : ℂ), ‖z‖ = 1 → z.im ≠ 0 →
    (∀ r : ℝ, |r| < 1 → (∑' n : ℕ, ((r : ℂ)*z)^n) - 1/2 =
      (1 - (r : ℂ)*z)⁻¹ - 1/2) ∧
    Filter.Tendsto (fun r : ℝ => (1 - (r : ℂ)*z)⁻¹ - 1/2)
      (nhds 1) (nhds ((1-z)⁻¹ - 1/2)) ∧ (1-z)⁻¹ - 1/2 ≠ 0 := by sorry

end OMA.S_mo_255442
