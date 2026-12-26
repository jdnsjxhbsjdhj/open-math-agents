import Mathlib

namespace OMA.S_mo_321704

/-!
# Confluent Heun equation: Frobenius indicial roots, hypergeometric limit, and exact Wronskian

Source: https://mathoverflow.net/q/321704 (question body states the confluent Heun equation
y''(z) + (4 p + gamma / z + delta / (z - 1)) y'(z) + ((4 p alpha z - sigma) / (z (z - 1))) y(z) = 0
with regular singular points at z = 0, 1 and irregular singularity at z = infinity).

Formalized here are the exact local Frobenius, asymptotic, degeneration, and Wronskian identities:
(1) exact Frobenius indicial polynomials and local exponents at both regular singular points:
    - at z = 0: rho * (rho - 1) + gamma * rho = 0 iff rho = 0 or rho = 1 - gamma;
    - at z = 1: rho * (rho - 1) + delta * rho = 0 iff rho = 0 or rho = 1 - delta;
(2) exact irregular-singularity exponential characteristic roots at z = infinity:
    mu^2 + 4 * p * mu = 0 iff mu = 0 or mu = -4 * p;
(3) exact constant solution y(z) = 1 when alpha = 0 and sigma = 0, and exact reduction at p = 0
    to the Gauss hypergeometric ODE z (z - 1) y'' + (gamma (z - 1) + delta z) y' - sigma y = 0;
(4) exact Abel-Wronskian identity on (1, infty) for any two solutions y_1, y_2 of the confluent
    Heun equation: their Wronskian W(z) = y_1(z) y_2'(z) - y_1'(z) y_2(z) solves
    W' + (4 p + gamma / z + delta / (z - 1)) W = 0, and W(z) = C * exp(-4 p z) * z^{-gamma} *
    (z - 1)^{-delta} satisfies this exact ODE identically for all z > 1.

Not formalized: global two-point connection coefficients between local Frobenius solutions at
z = 0 and z = 1 (Schafke-Schmidt asymptotic formulas).

Credit: @yhay81
-/

noncomputable def cheCoeff (p γ δ z : ℝ) : ℝ := 4 * p + γ / z + δ / (z - 1)

noncomputable def cheQ (p α σ z : ℝ) : ℝ := (4 * p * α * z - σ) / (z * (z - 1))

noncomputable def cheWronsk (p γ δ C z : ℝ) : ℝ :=
  C * Real.exp (-4 * p * z) * z ^ (-γ) * (z - 1) ^ (-δ)

theorem main : (∀ (ρ γ δ : ℝ), (ρ * (ρ - 1) + γ * ρ = 0 ↔ ρ = 0 ∨ ρ = 1 - γ) ∧ (ρ * (ρ - 1) + δ * ρ = 0 ↔ ρ = 0 ∨ ρ = 1 - δ)) ∧ (∀ (μ p : ℝ), μ ^ 2 + 4 * p * μ = 0 ↔ μ = 0 ∨ μ = -4 * p) ∧ (∀ (p γ δ z : ℝ), z ≠ 0 → z ≠ 1 → 0 + cheCoeff p γ δ z * 0 + cheQ p 0 0 z * 1 = 0) ∧ (∀ (γ δ σ z : ℝ), z ≠ 0 → z ≠ 1 → z * (z - 1) * cheCoeff 0 γ δ z = γ * (z - 1) + δ * z ∧ z * (z - 1) * cheQ 0 0 σ z = -σ) ∧ (∀ (p γ δ C z : ℝ), 1 < z → deriv (cheWronsk p γ δ C) z + cheCoeff p γ δ z * cheWronsk p γ δ C z = 0) ∧ (∀ (p α σ γ δ z y1 y1' y1'' y2 y2' y2'' : ℝ), y1'' + cheCoeff p γ δ z * y1' + cheQ p α σ z * y1 = 0 → y2'' + cheCoeff p γ δ z * y2' + cheQ p α σ z * y2 = 0 → (y1 * y2'' - y1'' * y2) + cheCoeff p γ δ z * (y1 * y2' - y1' * y2) = 0) := by sorry

end OMA.S_mo_321704
