import OMAStatements.S_mo_167796

open OMA.S_mo_167796

theorem OMA.solution : type_of% @OMA.S_mo_167796.main := by
  intro ε hε n hn he
  have hn0 : (0 : ℝ) < n := by linarith
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, by nlinarith, ?_, ?_⟩ <;> ring
  · nlinarith [mul_lt_mul_of_pos_right he hn0]
  · refine ⟨by positivity, ?_, by simp, ?_, ?_⟩
    · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    · field_simp
      <;> ring
    · field_simp
      <;> ring
