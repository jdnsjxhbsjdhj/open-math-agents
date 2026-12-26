import Mathlib

namespace OMA.S_mo_262615

/-!
# Wildberger moment map of unitary representations: reality, invariance, and convex hull

Source: https://mathoverflow.net/q/262615 (question body recalls Wildberger's moment map
Psi_pi(xi)(X) = (1/i) <d pi(X) xi, xi> / <xi, xi> for a unitary representation pi of a real
Lie group G on a Hilbert space H, and Wildberger's theorem that its closure coincides with the
closed convex hull of the coadjoint orbit).

Formalized here are the exact algebraic and spectral properties of the Wildberger moment map
for skew-adjoint operators A (A* = -A) representing d pi(X) on C^n:
(1) exact real-valuedness: for every skew-adjoint matrix A and every nonzero vector xi in C^n,
    (-i) <A xi, xi> / <xi, xi> has imaginary part 0 and equals Im <A xi, xi> / |xi|^2;
(2) exact projective (nonzero complex scalar) invariance: Psi_A(c xi) = Psi_A(xi) for c != 0;
(3) exact coadjoint equivariance under unitary operators U (U* U = 1):
    Psi_{U A U*}(U xi) = Psi_A(xi);
(4) exact maximal-torus convex-hull theorem: for any diagonal skew-adjoint operator
    A = diag(i lam_0, ..., i lam_{n-1}) with real lam_k and any nonzero xi in C^n,
    Psi_A(xi) = sum_k p_k lam_k is a convex combination (p_k >= 0, sum p_k = 1), lies in
    [min_k lam_k, max_k lam_k], and attains every vertex lam_k at the basis vector e_k.

Not formalized: the p-adic smooth representation analogue asked about in the question body,
nor infinite-dimensional C^infty vector domains.

Credit: @yhay81
-/

noncomputable def wildbergerPsi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (ξ : Fin n → ℂ) : ℂ :=
  (-Complex.I) * (dotProduct (star ξ) (A.mulVec ξ)) / (dotProduct (star ξ) ξ)

theorem main : (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (ξ : Fin n → ℂ), A.conjTranspose = -A → ξ ≠ 0 → (wildbergerPsi A ξ).im = 0 ∧ (wildbergerPsi A ξ).re = (dotProduct (star ξ) (A.mulVec ξ)).im / ∑ k : Fin n, Complex.normSq (ξ k)) ∧ (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (ξ : Fin n → ℂ) (c : ℂ), c ≠ 0 → wildbergerPsi A (c • ξ) = wildbergerPsi A ξ) ∧ (∀ (n : ℕ) (A U : Matrix (Fin n) (Fin n) ℂ) (ξ : Fin n → ℂ), U.conjTranspose * U = 1 → wildbergerPsi (U * A * U.conjTranspose) (U.mulVec ξ) = wildbergerPsi A ξ) ∧ (∀ (n : ℕ) (lam : Fin n → ℝ) (ξ : Fin n → ℂ), ξ ≠ 0 → let A := Matrix.diagonal (fun k : Fin n => (lam k : ℂ) * Complex.I); let S := ∑ k : Fin n, Complex.normSq (ξ k); let p := fun k : Fin n => Complex.normSq (ξ k) / S; (∀ k : Fin n, 0 ≤ p k) ∧ (∑ k : Fin n, p k) = 1 ∧ (wildbergerPsi A ξ).re = ∑ k : Fin n, p k * lam k ∧ (∀ k : Fin n, (wildbergerPsi A (Pi.single k 1)).re = lam k) ∧ (∀ lo hi : ℝ, (∀ k : Fin n, lo ≤ lam k ∧ lam k ≤ hi) → lo ≤ (wildbergerPsi A ξ).re ∧ (wildbergerPsi A ξ).re ≤ hi)) := by sorry

end OMA.S_mo_262615
