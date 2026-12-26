import Mathlib

namespace OMA.S_g_input_sparsity_spectral_lra

/-- Action of a real `m × n` matrix on `EuclideanSpace ℝ (Fin n)` via `Matrix.mulVec`. -/
noncomputable def matVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (M.mulVec (WithLp.ofLp x))

/-- Three foundational theorems on spectral low-rank approximation `‖A - Z Z.transpose A‖₂ ≤ (1 + ε) σ_{k+1}(A)`
for matrices `A ∈ ℝ^{n×n}` and orthonormal column bases `Z ∈ ℝ^{n×k}`:
(1) Eckart–Young–Mirsky spectral lower bound: if `A` maps `k + 1` orthonormal vectors to pairwise
    orthogonal vectors of norm `≥ σ`, then no `Z ∈ ℝ^{n×k}` with orthonormal columns achieves
    spectral error `< σ`;
(2) Exact spectral optimality at `ε = 0`: given a singular value decomposition `(u, v, s)` of `A`
    with nonincreasing singular values `s` and `k < n`, the top-`k` left singular matrix `Z` has
    orthonormal columns and satisfies `‖(A - Z Z.transpose A) x‖ ≤ s_k ‖x‖` for all `x`;
(3) Halko–Martinsson–Tropp / Woodruff structural sketching theorem: if `A = A_k + A_tail` splits
    across an orthonormal top-`k` right subspace `V₁` with `‖A_tail‖₂ ≤ σ`, and a sketch `Y = A Ω`
    admits a right inverse `W` of `V₁.transpose Ω` with distortion `‖A_tail Ω W‖₂ ≤ γ σ`, then any
    orthonormal basis `Z` capturing `col(Y)` satisfies `‖(A - Z Z.transpose A) x‖ ≤ √(1 + γ²) σ ‖x‖`, and
    hence `‖(A - Z Z.transpose A) x‖ ≤ (1 + ε) σ ‖x‖` whenever `0 < ε` and `γ² ≤ 2 ε + ε²`. -/
theorem main :
    (∀ (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ)
      (σ : ℝ) (v : Fin (k + 1) → EuclideanSpace ℝ (Fin n)),
      0 ≤ σ →
      Z.transpose * Z = 1 →
      Orthonormal ℝ v →
      (∀ i j : Fin (k + 1), i ≠ j → inner ℝ (matVec A (v i)) (matVec A (v j)) = 0) →
      (∀ j : Fin (k + 1), σ ≤ ‖matVec A (v j)‖) →
      ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧ σ ≤ ‖matVec (A - Z * Z.transpose * A) x‖) ∧
    (∀ (n k : ℕ) (hk : k < n) (A : Matrix (Fin n) (Fin n) ℝ)
      (u v : Fin n → EuclideanSpace ℝ (Fin n)) (s : Fin n → ℝ),
      Orthonormal ℝ u →
      Orthonormal ℝ v →
      (∀ j : Fin n, 0 ≤ s j) →
      (∀ i j : Fin n, i ≤ j → s j ≤ s i) →
      (∀ j : Fin n, matVec A (v j) = s j • u j) →
      ∃ Z : Matrix (Fin n) (Fin k) ℝ,
        Z.transpose * Z = 1 ∧
        ∀ x : EuclideanSpace ℝ (Fin n), ‖matVec (A - Z * Z.transpose * A) x‖ ≤ s ⟨k, hk⟩ * ‖x‖) ∧
    (∀ (n k ℓ k' : ℕ) (A A_k A_tail : Matrix (Fin n) (Fin n) ℝ)
      (V₁ : Matrix (Fin n) (Fin k) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ)
      (W : Matrix (Fin ℓ) (Fin k) ℝ) (Z : Matrix (Fin n) (Fin k') ℝ)
      (σ γ ε : ℝ),
      0 ≤ σ → 0 ≤ γ → 0 < ε →
      A = A_k + A_tail →
      V₁.transpose * V₁ = 1 →
      A_k * (V₁ * V₁.transpose) = A_k →
      A_tail * V₁ = 0 →
      (∀ x : EuclideanSpace ℝ (Fin n), ‖matVec A_tail x‖ ≤ σ * ‖x‖) →
      (V₁.transpose * Ω) * W = 1 →
      (∀ u : EuclideanSpace ℝ (Fin k), ‖matVec (A_tail * Ω * W) u‖ ≤ γ * σ * ‖u‖) →
      Z.transpose * Z = 1 →
      (1 - Z * Z.transpose) * (A * Ω) = 0 →
      (∀ x : EuclideanSpace ℝ (Fin n),
        ‖matVec (A - Z * Z.transpose * A) x‖ ≤ Real.sqrt (1 + γ ^ 2) * σ * ‖x‖) ∧
      (γ ^ 2 ≤ 2 * ε + ε ^ 2 →
        ∀ x : EuclideanSpace ℝ (Fin n),
          ‖matVec (A - Z * Z.transpose * A) x‖ ≤ (1 + ε) * σ * ‖x‖)) := by
  sorry

end OMA.S_g_input_sparsity_spectral_lra
