import OMAStatements.S_mo_189082

open OMA.S_mo_189082

theorem OMA.solution : type_of% @OMA.S_mo_189082.main := by
  intro K _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, H, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [F, H, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, F, H, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · intro h
    have h02 := congrFun (congrFun h 0) 2
    simp [E, Matrix.mul_apply, Fin.sum_univ_three] at h02
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, Matrix.mul_apply, Fin.sum_univ_three]
