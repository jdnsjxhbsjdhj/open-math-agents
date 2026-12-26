import Mathlib

namespace OMA.S_mo_279195

/-!
# Donaldson's Hermitian metric distance sigma(H, K) and exponential decay

Source: https://mathoverflow.net/q/279195 (question body studies Donaldson's Hermitian-Yang-Mills
flow and the metric distance sigma(H, K) = Tr(H^(-1) K) + Tr(K^(-1) H) - 2 rank(E), together with
differential inequalities yielding exponential decay of sigma).

Formalized here are the exact algebraic, congruence-invariance, positivity, and ODE-decay
properties of Donaldson's distance functional sigma(H, K):
(1) symmetry sigma(H, K) = sigma(K, H) and GL_r(C) congruence invariance
    sigma(g^* H g, g^* K g) = sigma(H, K) for all invertible H, K, g in Mat_r(C);
(2) exact nonnegativity and definiteness on positive diagonal Hermitian metrics
    (and hence on simultaneously diagonalizable pairs via (1)): sigma(diag h, diag k) >= 0, with
    equality if and only if h = k;
(3) exact nonnegativity and definiteness on all positive definite 2 x 2 Hermitian matrices:
    for H, K in Mat_2(C) with H^* = H, K^* = K, and positive definiteness, sigma(H, K) >= 0 and
    sigma(H, K) = 0 if and only if H = K (using det(H^(-1) K) > 0 and AM-GM on its eigenvalues);
(4) differential Grönwall decay: if sigma : R -> R satisfies sigma'(t) <= -c * sigma(t) for all
    t >= 0 with c > 0, then sigma(t) <= sigma(0) * exp(-c * t) for all t >= 0, hence sigma(t) -> 0
    as t -> +infty when sigma(t) >= 0.

Not formalized: C^infty convergence of Donaldson's infinite-dimensional Hermitian-Yang-Mills flow
to a Hermite-Einstein metric on a stable holomorphic vector bundle.

Credit: @yhay81
-/

noncomputable def donSigma (r : ℕ) (H K : Matrix (Fin r) (Fin r) ℂ) : ℝ := (H⁻¹ * K).trace.re + (K⁻¹ * H).trace.re - 2 * (r : ℝ)

def isPD2 (H : Matrix (Fin 2) (Fin 2) ℂ) : Prop := H.conjTranspose = H ∧ ∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (dotProduct (star v) (H.mulVec v)).re

theorem main : (∀ (r : ℕ) (H K g : Matrix (Fin r) (Fin r) ℂ), IsUnit H.det → IsUnit K.det → IsUnit g.det → donSigma r H K = donSigma r K H ∧ donSigma r (g.conjTranspose * H * g) (g.conjTranspose * K * g) = donSigma r H K) ∧ (∀ (r : ℕ) (h k : Fin r → ℝ), (∀ i, 0 < h i) → (∀ i, 0 < k i) → let H : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i => (h i : ℂ); let K : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i => (k i : ℂ); 0 ≤ donSigma r H K ∧ (donSigma r H K = 0 ↔ h = k)) ∧ (∀ (H K : Matrix (Fin 2) (Fin 2) ℂ), isPD2 H → isPD2 K → 0 ≤ donSigma 2 H K ∧ (donSigma 2 H K = 0 ↔ H = K)) ∧ (∀ (σ : ℝ → ℝ) (c : ℝ), 0 < c → (∀ t : ℝ, 0 ≤ t → DifferentiableAt ℝ σ t ∧ deriv σ t ≤ -c * σ t) → (∀ t : ℝ, 0 ≤ t → σ t ≤ σ 0 * Real.exp (-c * t)) ∧ ((∀ t : ℝ, 0 ≤ t → 0 ≤ σ t) → Filter.Tendsto σ Filter.atTop (nhds 0))) := by sorry

end OMA.S_mo_279195
