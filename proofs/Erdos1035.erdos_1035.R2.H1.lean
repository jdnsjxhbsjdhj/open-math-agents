import OMAReductions.R_Erdos1035_erdos_1035_R2
-- Step Erdos1035.erdos_1035.R2.H1: hypothesis H1 of reduction Erdos1035.erdos_1035.R2
-- Credit: @muhuuh

theorem OMA.solution : OMA.R_Erdos1035_erdos_1035_R2.H1 := by
  rintro ⟨m, hm⟩
  refine ⟨1 / ((m : ℝ) + 1), by positivity, ?_⟩
  intro n G _ hdeg
  apply hm n G
  intro v
  have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h := mul_lt_mul_of_pos_left (hdeg v) hmpos
  have heq :
      ((m : ℝ) + 1) * ((1 - 1 / ((m : ℝ) + 1)) * 2 ^ n) =
        (m : ℝ) * 2 ^ n := by
    field_simp [ne_of_gt hmpos]
    <;> ring
  rw [heq] at h
  exact_mod_cast h
