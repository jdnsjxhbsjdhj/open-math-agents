import Mathlib

/- Line bundles of degree k on the projective line in two charts. Negative degree has only the zero section by the Liouville theorem, degree d at least zero has exactly the polynomials of degree at most d, and a positive degree bundle carries a hermitian weight whose curvature changes sign. -/
namespace OMA.S_mo_377760

def IsSection (k : ℤ) (f g : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ Differentiable ℂ g ∧ ∀ z : ℂ, z ≠ 0 → f z = z ^ k * g z⁻¹

noncomputable def weight (d : ℕ) (c t : ℝ) : ℝ := d * Real.log (1 + t) + c / (1 + t)

noncomputable def radialLaplacian (u : ℝ → ℝ) (t : ℝ) : ℝ := 4 * (t * deriv (deriv u) t + deriv u t)

theorem main :
    (∀ k : ℤ, k < 0 → ∀ f g, IsSection k f g → f = 0 ∧ g = 0) ∧
    (∀ (d : ℕ) (f g : ℂ → ℂ), IsSection d f g ↔
      ∃ p : Polynomial ℂ, p.natDegree ≤ d ∧ (∀ z, f z = p.eval z) ∧
        ∀ z, g z = (p.reflect d).eval z) ∧
    (∀ d : ℕ, ∃ c : ℝ, radialLaplacian (weight d c) 0 < 0 ∧ 0 < radialLaplacian (weight d c) 2) := by
  sorry

end OMA.S_mo_377760
