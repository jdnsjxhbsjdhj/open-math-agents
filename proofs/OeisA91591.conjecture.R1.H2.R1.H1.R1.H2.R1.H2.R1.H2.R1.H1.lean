import OMAReductions.R_OeisA91591_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @wholien
theorem OMA.solution : OMA.R_OeisA91591_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro B _ hB
  exact ⟨10457, Nat.lt_succ_of_le hB, by norm_num, by norm_num⟩
