import OMAReductions.R_oeis_a089654_R1_H2_R2_H2_R1_H3_R1

theorem OMA.solution : OMA.R_oeis_a089654_R1_H2_R2_H2_R1_H3_R1.H1 := by
  intro n hlo hhi hr hm hmod hlt
  have hs : 2*n+1 ≤ 639 := Nat.succ_le_succ (Nat.mul_le_mul_left 2 hhi)
  exact (not_lt_of_ge (le_trans hs (by norm_num : 639 ≤ 2^58+59))) hlt
