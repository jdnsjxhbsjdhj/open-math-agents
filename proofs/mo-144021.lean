import OMAStatements.S_mo_144021

open OMA.S_mo_144021

theorem OMA.solution : type_of% @OMA.S_mo_144021.main := by
  constructor
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | decide | norm_num [Matrix.det_fin_two]
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i
      fin_cases i <;> decide
    · exact Equiv.swap_mul_self _ _
    · exact Equiv.swap_mul_self _ _
    · rw [Fintype.card_perm]
      decide
