import OMAReductions.R_Erdos324_erdos_324_variants_quintic_R1_H1_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos324_erdos_324_variants_quintic_R1_H1_R1_H3_R1.H1 := by
  intro A B r s hb hba large prod
  have diff : 0 < A - B := sub_pos.mpr hba
  have sum : 0 < A + B := by omega
  have hs : 0 < s := sum.trans large
  have fact : 5 * r * s = (A - B) * (A + B) := by rw [prod]; ring
  constructor
  · have pos : 0 * s < 5 * r * s := by
      rw [zero_mul, fact]
      exact mul_pos diff sum
    have := lt_of_mul_lt_mul_right pos hs.le
    omega
  · apply lt_of_mul_lt_mul_right _ hs.le
    rw [fact]
    exact mul_lt_mul_of_pos_left large diff
