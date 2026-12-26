import OMAReductions.R_oeis_a000079_R1_H3_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a000079_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n _ hn hr _
  have h : n = 47 ∨ n = 111 ∨ n = 207 ∨ n = 239 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨88, by decide +kernel⟩
  · exact ⟨50, by decide +kernel⟩
  · exact ⟨21, by decide +kernel⟩
  · exact ⟨32, by decide +kernel⟩
