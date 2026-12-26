import Mathlib

namespace OMA.S_mo_281782

/-!
# Bispectrality: exponential, cosine, and Airy self-dual spectral pairs and diagonal centralizers

Source: https://mathoverflow.net/q/281782 (question body introduces the bispectral problem for
two commuting families of Hamiltonians with a joint wave function psi(x, y) satisfying both a
spectral equation in x with eigenvalue depending on y and a dual spectral equation in y with
eigenvalue depending on x).

Formalized here are the exact analytic and matrix-spectral bispectral identities:
(1) exact Fourier/exponential self-dual bispectral pair psi(x, y) = exp(x * y) on R:
    d_x psi = y * psi, d_y psi = x * psi, and for every order n : N,
    d_x^n psi(x, y) = y^n * psi(x, y) and d_y^n psi(x, y) = x^n * psi(x, y);
(2) exact cosine Sturm-Liouville bispectral pair psi(x, y) = cos(x * y) on R:
    -d_x^2 psi(x, y) = y^2 * psi(x, y) and -d_y^2 psi(x, y) = x^2 * psi(x, y);
(3) exact Airy bispectral pair: for any twice-differentiable function Ai : R -> R obeying the
    Airy ODE Ai''(z) = z * Ai(z), the shifted kernel psi(x, y) = Ai(x + y) satisfies both
    (d_x^2 - x) psi(x, y) = y * psi(x, y) and (d_y^2 - y) psi(x, y) = x * psi(x, y);
(4) exact finite-dimensional non-degenerate centralizer theorem: if D = diagonal(e) with e
    injective (simple spectrum), then a matrix A commutes with D iff A is diagonal!

Not formalized: classification of all bispectral Schrodinger operators (Duistermaat-Grunbaum)
or infinite-dimensional rigged Hilbert-space spectral expansions.

Credit: @yhay81
-/

universe u

theorem main : (∀ (n : ℕ) (x y : ℝ), deriv^[n] (fun s : ℝ => Real.exp (s * y)) x = y ^ n * Real.exp (x * y) ∧ deriv^[n] (fun t : ℝ => Real.exp (x * t)) y = x ^ n * Real.exp (x * y)) ∧ (∀ (x y : ℝ), -deriv (deriv (fun s : ℝ => Real.cos (s * y))) x = y ^ 2 * Real.cos (x * y) ∧ -deriv (deriv (fun t : ℝ => Real.cos (x * t))) y = x ^ 2 * Real.cos (x * y)) ∧ (∀ (Ai : ℝ → ℝ), (∀ z, DifferentiableAt ℝ Ai z ∧ DifferentiableAt ℝ (deriv Ai) z ∧ deriv (deriv Ai) z = z * Ai z) → ∀ x y : ℝ, deriv (deriv (fun s => Ai (s + y))) x - x * Ai (x + y) = y * Ai (x + y) ∧ deriv (deriv (fun t => Ai (x + t))) y - y * Ai (x + y) = x * Ai (x + y)) ∧ (∀ (K : Type u) [Field K] (n : ℕ) (e : Fin n → K) (A : Matrix (Fin n) (Fin n) K), Function.Injective e → (Matrix.diagonal e * A = A * Matrix.diagonal e ↔ ∀ i j : Fin n, i ≠ j → A i j = 0)) := by sorry

end OMA.S_mo_281782
