import Mathlib

namespace OMA.S_mo_165888

/-!
# Exact Liouville domains, symplectization scaling, and wrapped Floer quadratic Hamiltonians

Source: https://mathoverflow.net/q/165888 (question body recalls exact Liouville domains
(M, d theta, theta, Z), the symplectic completion M_bar with coordinate rho = e^r on the
symplectization, asymptotically quadratic Hamiltonians rho^2 + f, and conical Lagrangians
satisfying theta_hat|_{L_i} = 0 for large rho).

Formalized here are the exact symplectic, Cartan-calculus, and Hamiltonian-action identities:
(1) exact Cartan magic formula for a Liouville vector field Z (i_Z d theta = theta,
    i_Z theta = 0): L_Z theta = d(i_Z theta) + i_Z d theta = theta, and
    L_Z (d theta) = d(i_Z d theta) = d theta (Liouville flow expands omega by e^r);
(2) exact symplectization exponential scaling (rho = e^r > 0): d/dr (e^r * alpha) = e^r * alpha,
    so the flow scales theta_hat by e^r, and the quadratic Hamiltonian H(rho) = rho^2 satisfies
    H'(rho) = 2 rho, H''(rho) = 2 > 0 (strictly convex), and H(c * rho) = c^2 * H(rho);
(3) exact conical-at-infinity Lagrangian invariance: for theta_hat = rho * alpha with rho > 0,
    theta_hat = 0 iff alpha = 0 (so conical ends over Legendrians satisfy theta_hat|_L = 0
    for all rho > 0);
(4) exact Hamiltonian symplectic action positivity: for H(rho) = rho^2 + c * rho, the slope
    H'(rho) = 2 rho + c is strictly increasing (tending to +infty), and the legendre/action term
    rho * H'(rho) - H(rho) = rho^2 is strictly positive for all rho > 0.

Not formalized: C^0 maximum-principle estimates for Floer cylinders or construction of
symplectic cohomology SH^*(M) / wrapped Floer cohomology WF^*(L_0, L_1).

Credit: @yhay81
-/

theorem main : (∀ (V : Type) [AddCommGroup V] (d iZ : V →+ V) (θ : V), iZ θ = 0 → iZ (d θ) = θ → d (iZ θ) + iZ (d θ) = θ ∧ d (iZ (d θ)) = d θ) ∧ (∀ (r α : ℝ), deriv (fun s : ℝ => Real.exp s * α) r = Real.exp r * α ∧ 0 < Real.exp r) ∧ (∀ (ρ α c : ℝ), (let H : ℝ → ℝ := fun s => s ^ 2; deriv H ρ = 2 * ρ ∧ deriv (deriv H) ρ = 2 ∧ H (c * ρ) = c ^ 2 * H ρ) ∧ (let Hc : ℝ → ℝ := fun s => s ^ 2 + c * s; 0 < ρ → 0 < ρ * deriv Hc ρ - Hc ρ ∧ deriv Hc ρ = 2 * ρ + c) ∧ (0 < ρ → (ρ * α = 0 ↔ α = 0))) ∧ Filter.Tendsto (fun ρ : ℝ => 2 * ρ) Filter.atTop Filter.atTop := by sorry

end OMA.S_mo_165888
