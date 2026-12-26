import OMAReductions.R_oeis_a117971_R1_H2_R2_H1_R1

theorem OMA.solution : OMA.R_oeis_a117971_R1_H2_R2_H1_R1.H1 := by
  intro t ht hbig
  norm_num at hbig
  omega
