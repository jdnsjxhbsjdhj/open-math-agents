import OMAStatements.S_mo_386697

open OMA.S_mo_386697

theorem OMA.solution : type_of% @OMA.S_mo_386697.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r A i j
    simp only [coxeterProd, Matrix.transpose_apply, mul_comm]
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [cartanB2, cartanC2] at h01
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · decide
  · simp only [Fin.sum_univ_five, lengthCountB2, poincareB2]
    norm_num
  · simp [poincareB2]
  · intro d
    fin_cases d <;> rfl
