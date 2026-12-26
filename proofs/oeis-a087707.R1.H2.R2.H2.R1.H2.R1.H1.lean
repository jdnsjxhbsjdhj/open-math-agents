import OMAReductions.R_oeis_a087707_R1_H2_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a087707_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro n _ hn hres _
  simp only [Nat.mod_eq_of_lt (show n < 729 by omega), Finset.mem_insert,
    Finset.mem_singleton] at hres
  have h : n = 218 ∨ n = 227 ∨ n = 233 ∨ n = 242 ∨ n = 299 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact ⟨8, by decide +kernel⟩
  · exact ⟨11, by decide +kernel⟩
  · exact ⟨11, by decide +kernel⟩
  · exact ⟨8, by decide +kernel⟩
  · exact ⟨8, by decide +kernel⟩
