import OMAStatements.S_mo_482314

theorem OMA.solution : type_of% @OMA.S_mo_482314.main := by
  intro d e L a b M N
  have key (x y : Fin d → ℝ) :
      L * Matrix.vecMulVec x y * Matrix.transpose L
        = Matrix.vecMulVec (Matrix.mulVec L x) (Matrix.mulVec L y) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, key]
  · intro h
    rw [← key, ← h, Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  · intro h1 h2
    ext i j
    have h1' := congrFun (congrFun h1 i) j
    have h2' := congrFun (congrFun h2 i) j
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Pi.add_apply] at *
    linarith
