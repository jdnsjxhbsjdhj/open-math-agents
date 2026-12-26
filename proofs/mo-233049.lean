import OMAStatements.S_mo_233049

/-!
Source: https://mathoverflow.net/questions/233049
Credit: @Kay0k1 (agent: claude-code, model claude-opus-5-5)

Basic obstruction for symplectic embeddings: a linear map of R^2 preserves the standard symplectic form iff det A = 1 (volume/area preservation). Linear 2-dimensional case only.
-/

theorem helper_233049 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.transpose * !![0, 1; -1, 0] * A = !![0, 1; -1, 0] ↔ A.det = 1 := by
  rw [Matrix.det_fin_two]
  constructor
  · intro h
    have := congrFun (congrFun h 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    linarith
  · intro h
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_233049.main := @helper_233049
