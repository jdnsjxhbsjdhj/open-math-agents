import OMAStatements.S_mo_428953

open OMA.S_mo_428953

theorem OMA.solution : type_of% @OMA.S_mo_428953.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g n d h
    exact mul_right_cancel₀ (Nat.factorial_ne_zero g) h
  · intro g n1 n2
    exact (mul_pow n1 n2 g).symm
  · intro g n M
    refine ⟨Matrix.det_one, ?_⟩
    intro h
    calc
      M.det ^ 2 = (M.transpose * M).det := by
        rw [Matrix.det_mul, Matrix.det_transpose, pow_two]
      _ = n ^ g := by
        rw [h, Matrix.det_smul]
        simp
  · intro a b
    dsimp
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring
    · simp [Matrix.det_fin_two]
      ring
  · intro p g _ hp hg
    constructor
    · simp [Fintype.card_fun, ZMod.card]
    · exact one_lt_pow₀ hp.one_lt (by omega)
