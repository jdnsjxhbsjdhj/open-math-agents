import OMAReductions.R_OeisA185150_conjecture_R1_H2_R2_H3_R1

theorem OMA.solution : OMA.R_OeisA185150_conjecture_R1_H2_R2_H3_R1.H1 := by
  intro n hn h2
  exfalso
  have h3 : (10 : ℕ) ^ 9 + 100 = 1000000100 := by norm_num
  rw [h3] at h2
  omega
