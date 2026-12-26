import OMAStatements.S_mo_182256
open OMA.S_mo_182256 Matrix
theorem OMA.solution : type_of% @OMA.S_mo_182256.main := by
  intro d M N
  have p (M N : Matrix (Fin d) (Fin d) ℝ) : rowSimplex (M * N) = N.vecMulLinear '' rowSimplex M := by
    unfold rowSimplex
    rw [LinearMap.image_convexHull, Set.image_insert_eq, map_zero, ← Set.range_comp]
    congr 2
  refine ⟨p M N, fun u v => ?_, fun hM => ⟨?_, fun i => ?_⟩⟩
  · simp only [vecMulLinear_apply, vecMul_transpose]
    rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm]
  · rw [← p, mul_nonsing_inv _ hM.isUnit]
  · exact congrFun (nonsing_inv_mul M hM.isUnit) i
