import OMAStatements.S_mo_246949

open OMA.S_mo_246949 CharTwo in
theorem OMA.solution : type_of% @OMA.S_mo_246949.main := by
  intro R I J _ _ A _ p q d i j a
  refine ⟨fun ha M hM k l => ?_, fun hij M => ?_, fun hij => ⟨fun h => ?_, fun ha k l => ?_⟩⟩
  · unfold rowAdd
    split_ifs with hk
    · subst hk
      exact add_mem (hM k l) (by simpa [← add_assoc] using SetLike.mul_mem_graded ha (hM j l))
    · exact hM k l
  · ext k l
    by_cases h : k = i <;> simp [rowAdd, h, hij.symm]
  · simpa [Matrix.one_apply, Matrix.single_apply, hij] using h i j
  · rw [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> simp_all [SetLike.one_mem_graded A]
