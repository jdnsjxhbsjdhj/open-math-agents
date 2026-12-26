import OMAReductions.R_Fermat_fermat_number_are_composite_R1_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Fermat_fermat_number_are_composite_R1_H2_R2_H2_R1.H2 := by
  intro n hn h
  rcases h with rfl | rfl <;> omega
