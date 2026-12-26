import OMAReductions.R_Erdos1083_erdos_1083_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1083_erdos_1083_R1_H2_R1_H2_R1.H1 := by
  intro S w
  simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℕ)) w
