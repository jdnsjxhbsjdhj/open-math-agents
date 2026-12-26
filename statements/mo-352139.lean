import Mathlib

namespace OMA.S_mo_352139

/-!
# Lippmann-Schwinger Helmholtz Green kernel and plane-wave spectrum

Source: https://mathoverflow.net/q/352139 (question body states the stationary Schrödinger equation
H psi = E_p psi with H = -Delta/(2m) + V, E_p = p^2/(2m), and the 3D Lippmann-Schwinger integral
equation involving the outgoing Helmholtz kernel exp(i p |x - y|) / |x - y|).

Formalized here are the exact PDE, Green-kernel, asymptotic, and algebraic equivalence identities:
(1) for any mass m > 0 and momentum p in R^3, the free plane wave phi(x) = exp(i p . x) satisfies
    -(1/(2m)) sum_{j<3} d_j^2 phi(x) = (||p||^2 / (2m)) phi(x) identically on R^3;
(2) for any wave number k in R and radius r > 0, the outgoing 3D Helmholtz Green kernel
    g_k(r) = exp(i k r) / r satisfies the exact radial Helmholtz equation
    g_k''(r) + (2 / r) g_k'(r) + k^2 g_k(r) = 0 (and thus -(1/(2m)) Delta_r g_k = (k^2/(2m)) g_k);
(3) exact modulus and decay: ||g_k(r)|| = 1 / r (independent of k), and g_k(r) -> 0 as r -> +infty
    and ||g_k(r)|| -> +infty as r -> 0+;
(4) exact algebraic equivalence between the stationary Schrödinger equation (H0 - E + V) psi = 0
    and the abstract Lippmann-Schwinger equation psi = phi - G0 (V psi) whenever G0 is a left and
    right inverse to H0 - E on the scattering domain and (H0 - E) phi = 0.

Not formalized: existence of Møller wave operators or modified Dollard/Coulomb scattering states
for the long-range 1/r Coulomb potential.

Credit: @yhay81
-/

noncomputable def helmK3 (k r : ℝ) : ℂ := Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / (r : ℂ)

theorem main : (∀ (m : ℝ) (p x : Fin 3 → ℝ), m ≠ 0 → -(1 / (2 * m) : ℂ) * (∑ j : Fin 3, deriv (deriv (fun s : ℝ => Complex.exp (Complex.I * ((p j * s + ∑ l ∈ Finset.univ.erase j, p l * x l : ℝ) : ℂ)))) (x j)) = (((∑ j : Fin 3, (p j) ^ 2) / (2 * m) : ℝ) : ℂ) * Complex.exp (Complex.I * ((∑ j : Fin 3, p j * x j : ℝ) : ℂ))) ∧ (∀ (k r : ℝ), 0 < r → deriv (deriv (helmK3 k)) r + ((2 / r : ℝ) : ℂ) * deriv (helmK3 k) r + ((k ^ 2 : ℝ) : ℂ) * helmK3 k r = 0) ∧ (∀ (k : ℝ), (∀ r : ℝ, 0 < r → ‖helmK3 k r‖ = r⁻¹) ∧ Filter.Tendsto (helmK3 k) Filter.atTop (nhds 0) ∧ Filter.Tendsto (fun r : ℝ => ‖helmK3 k r‖) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop) ∧ (∀ (X : Type) [AddCommGroup X] (L G V : X →+ X) (φ ψ : X), (∀ u, G (L u) = u) → (∀ u, L (G u) = u) → L φ = 0 → (L ψ + V ψ = 0 ↔ ∃ χ : X, L χ = 0 ∧ ψ = χ - G (V ψ)) ∧ (ψ = φ - G (V ψ) → L ψ + V ψ = 0)) := by sorry

end OMA.S_mo_352139
