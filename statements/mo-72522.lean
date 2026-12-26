import Mathlib

namespace OMA.S_mo_72522

/-!
# Fenchel-Nielsen coordinates: pants count, twist-parameter injectivity, and removable singularity

Source: https://mathoverflow.net/q/72522 (question body studies Fenchel-Nielsen coordinates
(l_j, theta_j) for j = 1, ..., 3g - 3 on Teichmuller space, asks how different twisting
parameters determine distinct points in Teichmuller space, and asks about Painleve's theorem
for holomorphic gluing along analytic curves).

Formalized here are the exact topological, hyperbolic-holonomy, and removable-singularity facts:
(1) exact pants-decomposition count for a closed orientable genus-g surface (g >= 2):
    P = 2g - 2 pairs of pants, C = 3g - 3 gluing cuffs, 3 * P = 2 * C, Euler characteristic
    P * (-1) = 2 - 2g, and total Fenchel-Nielsen dimension C + C = 6g - 6;
(2) exact hyperbolic twist-matrix group law and injectivity in SL_2(R):
    T(tau) = diag(exp(tau / 2), exp(-tau / 2)) satisfies det T(tau) = 1, T(0) = 1,
    T(tau_1) * T(tau_2) = T(tau_1 + tau_2), and T(tau_1) = T(tau_2) iff tau_1 = tau_2
    (showing that distinct real twisting parameters yield distinct hyperbolic gluing maps!);
(3) exact geodesic trace invariant for a hyperbolic matrix H(l) = diag(exp(l / 2), exp(-l / 2)):
    tr H(l) = 2 * cosh(l / 2) > 2 for l > 0, and H(l_1) = H(l_2) (or tr H(l_1) = tr H(l_2) for
    l_1, l_2 > 0) iff l_1 = l_2 (distinct cuff lengths yield non-conjugate holonomies!);
(4) exact 1D real analogue of Painleve's gluing/removable-singularity theorem: if h : R -> R is
    continuous at 0, differentiable on a punctured neighborhood of 0, and deriv h x -> L as
    x -> 0 (x != 0), then h is differentiable at 0 with deriv h 0 = L (MVT proof!).

Not formalized: Painleve's theorem for quasiconformal/holomorphic maps across analytic curves in C
or global real-analytic diffeomorphism of Fenchel-Nielsen coordinates onto Teich(Sigma_g).

Credit: @yhay81
-/

noncomputable def twistMat (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![Real.exp (τ / 2), 0], ![0, Real.exp (-τ / 2)]]

theorem main : (∀ g : ℕ, 2 ≤ g → let P := 2 * g - 2; let C := 3 * g - 3; 3 * P = 2 * C ∧ -(P : ℤ) = 2 - 2 * (g : ℤ) ∧ C + C = 6 * g - 6) ∧ (∀ τ τ₁ τ₂ : ℝ, (twistMat τ).det = 1 ∧ twistMat 0 = 1 ∧ twistMat τ₁ * twistMat τ₂ = twistMat (τ₁ + τ₂) ∧ (twistMat τ₁ = twistMat τ₂ ↔ τ₁ = τ₂)) ∧ (∀ l₁ l₂ : ℝ, 0 < l₁ → 0 < l₂ → Matrix.trace (twistMat l₁) = 2 * Real.cosh (l₁ / 2) ∧ 2 < Matrix.trace (twistMat l₁) ∧ (Matrix.trace (twistMat l₁) = Matrix.trace (twistMat l₂) ↔ l₁ = l₂)) ∧ (∀ (h : ℝ → ℝ) (L : ℝ), ContinuousAt h 0 → (∀ᶠ x in nhdsWithin (0 : ℝ) {0}ᶜ, DifferentiableAt ℝ h x) → Filter.Tendsto (deriv h) (nhdsWithin (0 : ℝ) {0}ᶜ) (nhds L) → HasDerivAt h L 0) := by sorry

end OMA.S_mo_72522
