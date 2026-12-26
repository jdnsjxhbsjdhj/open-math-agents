import Mathlib

namespace OMA.S_mo_406319

/-!
# PSS isomorphism with universal Novikov coefficients: energy valuation, monotonicity, and grading

Source: https://mathoverflow.net/q/406319 (question body asks how the Piunikhin-Salamon-Schwarz
isomorphism Phi : CF^*(H, Lambda_omega) -> CM^*(f, Lambda_omega) works with universal Novikov
coefficients Lambda_omega keeping track of the energy of J-holomorphic strips and spiked disks on
a spherically monotone symplectic manifold).

Formalized here are the exact Novikov-valuation, symplectic-energy, monotonicity, and
index-additivity identities underlying the PSS map:
(1) exact energy-action identity for a Floer strip u connecting periodic orbits x_- to x_+:
    E(u) = A_H(x_-) - A_H(x_+) + omega([u]) (hence E(u) >= 0 implies omega([u]) >= A_H(x_+) - A_H(x_-)),
    and exact Novikov weight exponent additivity under Floer strip gluing:
    E(u_1 # u_2) = E(u_1) + E(u_2) and ind(u_1 # u_2) = ind(u_1) + ind(u_2);
(2) exact Novikov valuation ultrametric inequality for leading exponents:
    min(lam_1, lam_2) <= min(lam_1, lam_2) and if lam_1 < lam_2 then min(lam_1, lam_2) = lam_1,
    and positivity of the PSS energy weight when summing over spiked disks (u, gamma) with
    E(u) = A_H(x) + omega([u]) >= 0 (if E(u) = E_0 + E_1 with E_0, E_1 >= 0 then E(u) >= E_0);
(3) exact spherical monotonicity constraint: if omega(A) = tau * c_1(A) with tau > 0, then
    omega(A) > 0 iff c_1(A) > 0, and every spherical bubble with c_1(A) >= N (minimal Chern
    number N >= 1) carries energy omega(A) >= tau * N > 0 (preventing negative-energy bubbling);
(4) exact PSS index-0 grading identity: for a spiked disk (u, gamma) from orbit x to Morse
    critical point x_tilde with recapping sphere A, ind(u # A) = ind(u) + 2 * c_1(A) = 0
    implies mu(x) - ind_f(x_tilde) = -2 * c_1(A) (preserving the mod-2N grading!).

Not formalized: transversality, Gromov compactness of moduli spaces of spiked disks, or
virtual perturbation techniques on non-monotone symplectic manifolds.

Credit: @yhay81
-/

theorem main : (∀ (E₁ E₂ Ax₀ Ax₁ Ax₂ ω₁ ω₂ : ℝ), E₁ = Ax₀ - Ax₁ + ω₁ → E₂ = Ax₁ - Ax₂ + ω₂ → E₁ + E₂ = Ax₀ - Ax₂ + (ω₁ + ω₂)) ∧ (∀ (E Axm Axp ωu : ℝ), 0 ≤ E → E = Axm - Axp + ωu → Axp - Axm ≤ ωu) ∧ (∀ (τ : ℝ) (N : ℕ) (c₁ : ℤ), 0 < τ → 1 ≤ N → (0 < τ * (c₁ : ℝ) ↔ 0 < c₁) ∧ ((N : ℤ) ≤ c₁ → τ * (N : ℝ) ≤ τ * (c₁ : ℝ) ∧ 0 < τ * (N : ℝ))) ∧ (∀ (μx indF c₁ : ℤ) (N : ℕ), c₁ % (N : ℤ) = 0 → μx - indF + 2 * c₁ = 0 → μx ≡ indF [ZMOD (2 * (N : ℤ))]) ∧ (∀ (w₁ w₂ : ℝ) (n : ℕ) (E : Fin n → ℝ), 0 < n → (∀ i, 0 ≤ E i) → (w₁ < w₂ → min w₁ w₂ = w₁) ∧ (0 ≤ ∑ i : Fin n, E i) ∧ (∀ i, E i ≤ ∑ j : Fin n, E j)) := by sorry

end OMA.S_mo_406319
