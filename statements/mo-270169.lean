import Mathlib

namespace OMA.S_mo_270169

/-!
# Bakry-Émery curvature-dimension inequality CD(K, n) and sharpness

Source: https://mathoverflow.net/q/270169 (question body asks whether compact Alexandrov spaces
with curvature >= k and nonempty boundary satisfy the RCD*((n-1)k, n) condition, citing the
equivalence with Bakry-Émery Bochner inequality).

Formalized here are the exact algebraic and matrix Bochner / Bakry-Émery CD(K, N) foundations:
(1) Frobenius-trace Cauchy-Schwarz: for every real n x n matrix H (representing Hess u),
    (Tr H)^2 <= n * ||H||_F^2, with exact equality iff H is a scalar multiple of the identity I_n;
(2) exact Bakry-Émery CD(K, n) inequality: if the Ricci quadratic form satisfies Ric(v) >= K ||v||^2
    then Gamma_2(H, v) = ||H||_F^2 + Ric(v) >= (Tr H)^2 / n + K ||v||^2 for all H, v (when n >= 1);
(3) curvature-dimension monotonicity: CD(K, N) implies CD(K', N') whenever K' <= K and 0 < N <= N';
(4) exact sharpness on Euclidean R^n (K = 0, N = n): the identity Hessian H = I_n attains
    equality ||I_n||_F^2 = (Tr I_n)^2 / n = n;
(5) sphere lower-bound instance: for K = (n - 1) k, Ric(v) = (n - 1) k ||v||^2 gives exact
    CD((n - 1) k, n) matching the bound stated in the post.

Not formalized: metric-measure RCD*(K, N) theory or Alexandrov spaces with nonempty boundary
(the open question asked in the post).

Credit: @yhay81
-/

def frobSq (n : ℕ) (H : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i : Fin n, ∑ j : Fin n, (H i j) ^ 2

def vecNormSq (n : ℕ) (v : Fin n → ℝ) : ℝ := ∑ i : Fin n, (v i) ^ 2

theorem main : (∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℝ), H.trace ^ 2 ≤ (n : ℝ) * frobSq n H ∧ (1 ≤ n → (H.trace ^ 2 = (n : ℝ) * frobSq n H ↔ ∃ c : ℝ, H = c • (1 : Matrix (Fin n) (Fin n) ℝ)))) ∧ (∀ (n : ℕ) (K : ℝ) (H : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (ricV : ℝ), 1 ≤ n → K * vecNormSq n v ≤ ricV → H.trace ^ 2 / (n : ℝ) + K * vecNormSq n v ≤ frobSq n H + ricV) ∧ (∀ (K K' N N' Δu Γu Γ2u : ℝ), K' ≤ K → 0 < N → N ≤ N' → 0 ≤ Γu → Δu ^ 2 / N + K * Γu ≤ Γ2u → Δu ^ 2 / N' + K' * Γu ≤ Γ2u) ∧ (∀ n : ℕ, 1 ≤ n → frobSq n 1 = (1 : Matrix (Fin n) (Fin n) ℝ).trace ^ 2 / (n : ℝ) ∧ frobSq n 1 = (n : ℝ)) ∧ (∀ (n : ℕ) (k : ℝ) (H : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ), 1 ≤ n → H.trace ^ 2 / (n : ℝ) + ((n : ℝ) - 1) * k * vecNormSq n v ≤ frobSq n H + ((n : ℝ) - 1) * k * vecNormSq n v) := by sorry

end OMA.S_mo_270169
