import Mathlib

open Polynomial

/- Rank one comparison of algebraic and analytic de Rham cohomology. For the exponential connection d - c dz on the affine line, which is irregular at infinity, the algebraic operator is bijective while the analytic one is surjective with a one dimensional kernel. For the regular singular connection d - a dz/z on the punctured line, algebraic and analytic horizontal sections exist in exactly the same cases. -/
namespace OMA.S_mo_135060

theorem main :
    (∀ c : ℂ, c ≠ 0 →
      Function.Bijective (fun p : ℂ[X] => derivative p - C c * p) ∧
      (∀ f : ℂ → ℂ, Differentiable ℂ f →
        ((∀ z, deriv f z - c * f z = 0) ↔ ∃ b : ℂ, ∀ z, f z = b * Complex.exp (c * z))) ∧
      (∀ g : ℂ → ℂ, Differentiable ℂ g →
        ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ z, deriv f z - c * f z = g z)) ∧
    (∀ a : ℂ,
      ((∃ p : LaurentPolynomial ℂ, p ≠ 0 ∧ ∀ n : ℤ, ((n : ℂ) - a) * p.coeff n = 0) ↔
        ∃ n : ℤ, a = n) ∧
      ((∃ f : ℂ → ℂ, DifferentiableOn ℂ f {0}ᶜ ∧ (∃ z, z ≠ 0 ∧ f z ≠ 0) ∧
          ∀ z, z ≠ 0 → z * deriv f z = a * f z) ↔ ∃ n : ℤ, a = n)) := by
  sorry

end OMA.S_mo_135060
