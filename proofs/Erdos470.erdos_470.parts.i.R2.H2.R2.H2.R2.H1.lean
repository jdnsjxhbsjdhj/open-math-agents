import OMAReductions.R_Erdos470_erdos_470_parts_i_R2_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R2_H2_R2.H1 := by
  intro a p hp hap
  rw [hap.sum_divisors_mul, hp.divisors, Finset.sum_pair hp.ne_one.symm, Nat.add_comm 1 p]
