import Mathlib

/-!
# Structural error bound for the randomized range finder used in truncated SVD

Source: https://mathoverflow.net/questions/124552
Credit: @Kay0k1

A standard method for a rank k truncated SVD of a large dense matrix A multiplies A by a test
matrix Om, takes an orthogonal projector P onto a space containing the columns of A Om, and then
works with P A. Split the right space by orthonormal blocks V1 (k columns) and V2, and let W be a
right inverse of V1^T Om. With F(M) = trace(M^T M), the squared Frobenius norm:

F((1 - P) A) <= F(A V2) + F(A V2 (V2^T Om) W),

and if A V2 = 0 then P A = A. When V1, V2 are right singular vectors, F(A V2) is the optimal
rank k squared error (not proved here).

Scope: deterministic bound of Halko, Martinsson and Tropp (Theorem 9.1, Frobenius norm). No
probabilistic estimate, floating point analysis or running time threshold is proved.
-/

namespace OMA.S_mo_124552

open Matrix

theorem main :
    ∀ (m n k r l : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
      (V1 : Matrix (Fin n) (Fin k) ℝ) (V2 : Matrix (Fin n) (Fin r) ℝ)
      (Om : Matrix (Fin n) (Fin l) ℝ) (W : Matrix (Fin l) (Fin k) ℝ)
      (P : Matrix (Fin m) (Fin m) ℝ),
      V1ᵀ * V1 = 1 → V2ᵀ * V2 = 1 → V2ᵀ * V1 = 0 → V1 * V1ᵀ + V2 * V2ᵀ = 1 →
      V1ᵀ * Om * W = 1 →
      Pᵀ = P → P * P = P → P * (A * Om) = A * Om →
      let F : Matrix (Fin m) (Fin n) ℝ → ℝ := fun M => trace (Mᵀ * M)
      F ((1 - P) * A) ≤ F (A * V2 * V2ᵀ)
          + F (A * V2 * (V2ᵀ * Om) * W * V1ᵀ) ∧
      F (A * V2 * V2ᵀ) = trace ((A * V2)ᵀ * (A * V2)) ∧
      F (A * V2 * (V2ᵀ * Om) * W * V1ᵀ)
          = trace ((A * V2 * (V2ᵀ * Om) * W)ᵀ * (A * V2 * (V2ᵀ * Om) * W)) ∧
      (A * V2 = 0 → P * A = A) := by
  sorry

end OMA.S_mo_124552
