import OMAReductions.R_Erdos120_erdos_120_R1_H2_R1_H1_R1

open MeasureTheory

theorem OMA.solution : OMA.R_Erdos120_erdos_120_R1_H2_R1_H1_R1.H3 := by
  intro U hU
  refine lt_of_lt_of_le (tsub_pos_of_lt ?_) le_measure_sdiff
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  refine ((measure_iUnion_le U).trans (ENNReal.tsum_le_tsum hU)).trans_lt ?_
  simp only [one_div, pow_add, ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
  rw [pow_two, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]
  exact ENNReal.one_half_lt_one
