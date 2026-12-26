import OMAReductions.R_oeis_a087707_R1_H2_R2_H4_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a087707_R1_H2_R2_H4_R1_H2_R1.H1 := by
  intro n _ hn hres
  simp only [Nat.mod_eq_of_lt (show n < 729 by omega), Finset.mem_insert,
    Finset.mem_singleton] at hres
  omega
