import OMAStatements.S_mo_429740

open OMA.S_mo_429740

theorem OMA.solution : type_of% @OMA.S_mo_429740.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · rfl
  · decide
  · decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro n hn
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    refine ⟨by simp, ?_, ?_⟩ <;> field_simp [hn0] <;> ring
