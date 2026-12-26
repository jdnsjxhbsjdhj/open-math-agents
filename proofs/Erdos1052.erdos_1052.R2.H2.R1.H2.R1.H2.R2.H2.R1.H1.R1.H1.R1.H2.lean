import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro e hgt hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  omega
