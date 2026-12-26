import OMAReductions.R_OeisA135508_conjecture_R1_H2_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA135508_conjecture_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro p hp300 _ hp5 _ _ _ hmin _
  have hle : (p - 2).minFac ≤ p - 2 := Nat.minFac_le (by omega)
  omega
