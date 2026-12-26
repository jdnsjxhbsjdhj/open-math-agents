import Mathlib

namespace OMA.S_mo_259112

/-!
# Ohsawa-Takegoshi L^2-extension model bounds and multiplier-ideal integrability on the unit disk

Source: https://mathoverflow.net/q/259112 (question body states the Siu-Paun Ohsawa-Takegoshi
L^2-extension theorem with singular hermitian metric e^{-kappa}, i ddbar kappa >= 0, and
comments [C2] mention klt / multiplier ideal integrability on the central fiber).

Formalized here are the exact 1D/disk analytic ingredients of the L^2-extension inequality:
(1) subharmonic-to-convex correspondence: for any C^2 radial weight kappa(r) on (0, 1) with
    nonnegative radial Laplacian r^{-1} (r kappa'(r))' >= 0, the log-radius profile
    g(t) = kappa(exp t) has nonnegative second derivative g''(t) >= 0 (hence is convex on (-infty, 0));
(2) exact unit-disk Bergman L^2-norm of monomials z^k: (1/pi) int_D |z^k|^2 dA = int_0^1 2 r^{2k+1} dr
    = 1 / (k + 1) (in particular = 1 for the constant extension k = 0);
(3) exact singular-weight klt integrability threshold for e^{-kappa} = |z|^{-2 alpha}:
    for alpha < k + 1, int_eps^1 2 r^{2(k - alpha) + 1} dr -> 1 / (k + 1 - alpha) as eps -> 0+,
    whereas at alpha = k + 1, int_eps^1 2 r^{-1} dr = -2 log(eps) -> +infty (failure of L^2
    integrability precisely at the log-canonical threshold alpha = 1 for k = 0);
(4) exact circle Cauchy-Schwarz / mean-value inequality: for any continuous f : R -> R,
    (int_0^{2 pi} f(theta) d theta)^2 <= 2 pi * int_0^{2 pi} f(theta)^2 d theta.

Not formalized: the global Ohsawa-Takegoshi L^2-extension theorem on projective or Kahler
families (Cao / Siu-Paun).

Credit: @yhay81
-/

theorem main : (∀ (κ : ℝ → ℝ) (t : ℝ), (∀ᶠ s in nhds (Real.exp t), DifferentiableAt ℝ κ s) → DifferentiableAt ℝ (deriv κ) (Real.exp t) → (Real.exp t)⁻¹ * deriv (fun s : ℝ => s * deriv κ s) (Real.exp t) ≥ 0 → deriv (deriv (fun u : ℝ => κ (Real.exp u))) t ≥ 0) ∧ (∀ (k : ℕ), (∫ r in (0 : ℝ)..(1 : ℝ), 2 * r ^ (2 * k + 1)) = 1 / ((k : ℝ) + 1)) ∧ (∀ (k : ℕ) (α : ℝ), α < (k : ℝ) + 1 → Filter.Tendsto (fun ε : ℝ => ∫ r in ε..(1 : ℝ), 2 * r ^ (2 * ((k : ℝ) - α) + 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / ((k : ℝ) + 1 - α)))) ∧ (Filter.Tendsto (fun ε : ℝ => ∫ r in ε..(1 : ℝ), 2 * r⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop) ∧ (∀ (f : ℝ → ℝ), Continuous f → (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) ^ 2 ≤ 2 * Real.pi * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ ^ 2) := by sorry

end OMA.S_mo_259112
