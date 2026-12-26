import OMAStatements.S_mo_434488

theorem OMA.solution : type_of% @OMA.S_mo_434488.main := by
  intro A R _ _ F G d T
  constructor
  · constructor
    · intro h a b
      simpa [T, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun m : Matrix (Fin 2) (Fin 2) R => m 0 1) (h a b)
    · intro h a b
      ext i j
      fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_two, h]
  · intro c
    constructor
    · intro h a
      rw [eq_sub_iff_add_eq, add_comm]
      simpa [T, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun m : Matrix (Fin 2) (Fin 2) R => m 0 1) (h a)
    · intro h a
      ext i j
      fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_two, h]

