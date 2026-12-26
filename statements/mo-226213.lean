import Mathlib

/-!
# Abscissa of convergence of the Kummer-function Laplace transform for Asian options

Source: https://mathoverflow.net/questions/226213

The post inverts numerically
F(alpha) = (1/alpha) (2 S0 / sigma^2) Gamma(eta + 2 mu / sigma^2) / Gamma(2 eta + 2 mu / sigma^2)
           * integral over 0 < z < b / K of z^(eta - 2) M(eta, 2 eta + 2 mu / sigma^2, -z) dz,
where nu = 2 mu / sigma^2 - 1, eta = eta(alpha) = -nu/2 + sqrt(nu^2 + 8 alpha / sigma^2) / 2 and M is
the confluent hypergeometric (Kummer) function 1F1. The Mathematica code of the post integrates from
z = 0.001 instead of z = 0.

main: for mu > 0, sigma nonzero, alpha > 0 and any upper limit X > 0, the integrand
z^(eta - 2) M(eta, 2 eta + 2 mu / sigma^2, -z) is Lebesgue integrable on (0, X] if and only if
alpha > mu. So F(alpha) is defined exactly on the half line alpha > mu (the Geman-Yor condition
lambda > 2 (nu + 1) in the normalisation lambda = 4 alpha / sigma^2), a Bromwich contour must lie
to the right of Re alpha = mu, and for alpha <= mu the truncated integral starting at 0.001 is
finite but is not the transform.

kummerM a b z is the Kummer series sum over n of (a)_n / (b)_n z^n / n!, with the rising
factorials (a)_n written as finite products.
-/

namespace OMA.S_mo_226213

/-- The Kummer confluent hypergeometric function 1F1(a; b; z) as a power series. -/
noncomputable def kummerM (a b z : ℝ) : ℝ :=
  ∑' n : ℕ, (∏ i ∈ Finset.range n, (a + i)) / (∏ i ∈ Finset.range n, (b + i)) * z ^ n /
    (Nat.factorial n : ℝ)

/-- The exponent eta(alpha) of the post, with nu = 2 mu / sigma^2 - 1. -/
noncomputable def eta (μ σ α : ℝ) : ℝ :=
  -(2 * μ / σ ^ 2 - 1) / 2 + Real.sqrt ((2 * μ / σ ^ 2 - 1) ^ 2 + 8 * α / σ ^ 2) / 2

theorem main : ∀ μ σ α X : ℝ, 0 < μ → σ ≠ 0 → 0 < α → 0 < X →
    (MeasureTheory.IntegrableOn
      (fun z : ℝ => z ^ (eta μ σ α - 2) *
        kummerM (eta μ σ α) (2 * eta μ σ α + 2 * μ / σ ^ 2) (-z))
      (Set.Ioc 0 X) ↔ μ < α) := by
  sorry

end OMA.S_mo_226213
