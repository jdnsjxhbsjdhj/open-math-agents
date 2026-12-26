import OMAReductions.R_oeis_a365368_R1_H1_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a365368_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n _ hn hr hex
  have h : n = 5 ∨ n = 86 ∨ n = 167 ∨ n = 248 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨15, by decide, 10245, by decide +kernel⟩
  all_goals exact (hex (by decide +kernel)).elim
