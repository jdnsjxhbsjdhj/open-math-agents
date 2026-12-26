import OMAReductions.R_oeis_a087707_R1_H2_R1_H2_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a087707_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n _ hn hres _ _ _
  simp only [Nat.mod_eq_of_lt (show n < 729 by omega), Finset.mem_insert,
    Finset.mem_singleton] at hres
  rcases hres with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨9, by decide +kernel⟩
  · exact ⟨8, by decide +kernel⟩
  · exact ⟨12, by decide +kernel⟩
  · exact ⟨10, by decide +kernel⟩
  · exact ⟨8, by decide +kernel⟩
  · exact ⟨9, by decide +kernel⟩
  · exact ⟨16, by decide +kernel⟩
  · exact ⟨10, by decide +kernel⟩
