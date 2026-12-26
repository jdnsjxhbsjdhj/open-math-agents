import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H2_R1

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H2_R1.H2 := by
  intro α S c K m hs h
  by_contra hn
  push_neg at hn
  apply (not_lt_of_ge h)
  rw [Finset.mul_sum]
  calc
    _ < ∑ _ ∈ S, m := Finset.sum_lt_sum_of_nonempty hs fun a _ => hn (c a)
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]
