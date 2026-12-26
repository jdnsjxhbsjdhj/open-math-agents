import OMAReductions.R_Erdos125_erdos_125_variants_zero_density_R2_H1_R1

open Real

theorem OMA.solution : OMA.R_Erdos125_erdos_125_variants_zero_density_R2_H1_R1.H1 := by
  intro a b ha hb
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0]
  let u := ((a - b) / (a + b)) ^ 2
  have hu : 0 ≤ u := sq_nonneg _
  have hd : (a + b) * u ≤ 2 * (√a - √b) ^ 2 := by
    unfold u
    rw [div_pow]
    field_simp
    nlinarith only [sq_nonneg ((√a - √b) ^ 2),
      show (a - b) ^ 2 = (√a - √b) ^ 2 * (√a + √b) ^ 2 by
        rw [← mul_pow, mul_comm (√a - √b), ← sq_sub_sq, sq_sqrt ha, sq_sqrt hb],
      show (√a - √b) ^ 2 * ((√a + √b) ^ 2 + (√a - √b) ^ 2) =
          (√a - √b) ^ 2 * (2 * (a + b)) by
        congr 1
        nlinarith [sq_sqrt ha, sq_sqrt hb]]
  have hs : (√a + √b) ^ 2 ≤ (a + b) * (2 - u / 2) := by
    nlinarith [sq_sqrt ha, sq_sqrt hb]
  have hp : (1 + u / 8) ^ 2 * (2 - u / 2) ≤ 2 := by
    nlinarith [mul_nonneg (sq_nonneg u) hu, sq_nonneg u]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_sqrt h.le]
  calc
    _ ≤ (1 + u / 8) ^ 2 * ((a + b) * (2 - u / 2)) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = (1 + u / 8) ^ 2 * (2 - u / 2) * (a + b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hp h.le
