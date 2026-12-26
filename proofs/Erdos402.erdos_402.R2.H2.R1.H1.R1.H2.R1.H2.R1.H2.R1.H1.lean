import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @wholien
theorem OMA.solution : OMA.R_Erdos402_erdos_402_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x hlo hhi _
  by_cases h : x < 1700771
  · exact ⟨1700143, by norm_num, by omega, by omega⟩
  · exact ⟨1700771, by norm_num, by omega, by omega⟩
