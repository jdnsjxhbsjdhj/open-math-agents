import Mathlib

/-!
Source: https://mathoverflow.net/questions/482314
Credit: @Kay0k1

Functoriality of the level-2 signature group: on pairs (a, M) with product (a,M)(b,N) = (a+b, M+N+a tensor b) (Chen identity), a linear map L acts by (a,M) -> (L a, L M L^T) and this is a homomorphism, it preserves the group-like (shuffle) condition M + M^T = a tensor a, and group-like elements are closed under the product. Step-2 truncation over finite-dimensional real spaces only; no category of rough paths, no Hopf algebra of rooted trees.
-/

namespace OMA.S_mo_482314

theorem main :
  ∀ (d e : ℕ) (L : Matrix (Fin e) (Fin d) ℝ) (a b : Fin d → ℝ) (M N : Matrix (Fin d) (Fin d) ℝ),
    (L * (M + N + Matrix.vecMulVec a b) * Matrix.transpose L
        = L * M * Matrix.transpose L + L * N * Matrix.transpose L
          + Matrix.vecMulVec (Matrix.mulVec L a) (Matrix.mulVec L b)) ∧
    (M + Matrix.transpose M = Matrix.vecMulVec a a →
      L * M * Matrix.transpose L + Matrix.transpose (L * M * Matrix.transpose L)
        = Matrix.vecMulVec (Matrix.mulVec L a) (Matrix.mulVec L a)) ∧
    (M + Matrix.transpose M = Matrix.vecMulVec a a →
      N + Matrix.transpose N = Matrix.vecMulVec b b →
      (M + N + Matrix.vecMulVec a b) + Matrix.transpose (M + N + Matrix.vecMulVec a b)
        = Matrix.vecMulVec (a + b) (a + b)) := by
  sorry

end OMA.S_mo_482314
