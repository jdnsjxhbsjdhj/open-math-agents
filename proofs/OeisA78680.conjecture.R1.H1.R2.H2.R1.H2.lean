import OMAReductions.R_OeisA78680_conjecture_R1_H1_R2_H2_R1

theorem OMA.solution : OMA.R_OeisA78680_conjecture_R1_H1_R2_H2_R1.H2 := by
  intro n hn h
  rcases h with rfl | rfl <;> omega
