import Mathlib

namespace OMA.S_mo_238383

/-!
# Jacobi operator of a minimal surface and catenoid zero mode

Source: https://mathoverflow.net/q/238383 (question body considers the Jacobi operator Delta_g - 2 K_g
of a non-compact finite-index minimal surface in R^3, where Delta_g is the negative Laplacian and
K_g is the Gaussian curvature).

Formalized here are the exact curvature, variational, and model-surface facts for this operator:
(1) for principal curvatures k1, k2 in R of a minimal surface (mean curvature H = k1 + k2 = 0),
    the Gaussian curvature satisfies K = k1 * k2 = -k1^2 <= 0 and the squared norm of the second
    fundamental form satisfies |A|^2 = k1^2 + k2^2 = -2 * K >= 0 (so Delta - 2K = Delta + |A|^2);
(2) for any C^2 function u on [a, b] with Dirichlet boundary values u(a) = u(b) = 0, integration by
    parts yields the exact 1D Jacobi quadratic-form identity
    int_a^b u(t) * (-u''(t) + 2 K(t) u(t)) dt = int_a^b ((u'(t))^2 + 2 K(t) u(t)^2) dt;
(3) in the conformal coordinate t in R of the catenoid (metric g = cosh^2(t) (dt^2 + d theta^2),
    principal curvatures +-sech^2(t)), the surface is minimal with K(t) = -sech^4(t) < 0 and
    |A|^2 = 2 sech^4(t) = -2 K(t);
(4) the bounded translation Jacobi field u(t) = tanh(t) solves the exact conformal catenoid Jacobi
    equation u''(t) + 2 sech^2(t) u(t) = 0 identically on R (note -2 K * cosh^2(t) = 2 sech^2(t)),
    with u(0) = 0, u(t) -> +-1 as t -> +-infty, and boundedness |u(t)| < 1.

Not formalized: Weyl-law asymptotics or essential spectrum analysis for general non-compact
minimal surfaces in R^3 (the open question asked in the post and comments).

Credit: @yhay81
-/

noncomputable def sech (t : ℝ) : ℝ := (Real.cosh t)⁻¹

theorem main : (∀ k1 k2 : ℝ, k1 + k2 = 0 → k1 * k2 = -(k1 ^ 2) ∧ k1 * k2 ≤ 0 ∧ k1 ^ 2 + k2 ^ 2 = -2 * (k1 * k2) ∧ 0 ≤ k1 ^ 2 + k2 ^ 2) ∧ (∀ (a b : ℝ) (u K : ℝ → ℝ), a ≤ b → u a = 0 → u b = 0 → (∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ (deriv u) t) → ContinuousOn (fun t => (deriv u t) ^ 2) (Set.uIcc a b) → ContinuousOn (fun t => u t * deriv (deriv u) t) (Set.uIcc a b) → ContinuousOn (fun t => 2 * K t * (u t) ^ 2) (Set.uIcc a b) → (∫ t in a..b, u t * (-deriv (deriv u) t + 2 * K t * u t)) = ∫ t in a..b, ((deriv u t) ^ 2 + 2 * K t * (u t) ^ 2)) ∧ (∀ t : ℝ, (sech t) ^ 2 + (-(sech t) ^ 2) = 0 ∧ (sech t) ^ 2 * (-(sech t) ^ 2) = -(sech t) ^ 4 ∧ -(sech t) ^ 4 < 0 ∧ (sech t) ^ 4 + (sech t) ^ 4 = -2 * (-(sech t) ^ 4) ∧ -2 * (-(sech t) ^ 4) * (Real.cosh t) ^ 2 = 2 * (sech t) ^ 2) ∧ ((∀ t : ℝ, deriv (deriv Real.tanh) t + 2 * (sech t) ^ 2 * Real.tanh t = 0) ∧ Real.tanh 0 = 0 ∧ (∀ t : ℝ, |Real.tanh t| < 1) ∧ Filter.Tendsto Real.tanh Filter.atTop (nhds 1) ∧ Filter.Tendsto Real.tanh Filter.atBot (nhds (-1))) := by sorry

end OMA.S_mo_238383
