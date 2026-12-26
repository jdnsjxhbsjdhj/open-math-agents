import OMAReductions.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro p hp hprime h24 h840 h11 h13 hq hr h5 hc h7
  have hd : 5 ∣ p + 4 := by omega
  have hs : p = 1 ∨ p = 121 ∨ p = 241 := by omega
  rcases hs with h | h | h <;> subst p <;> norm_num at *
