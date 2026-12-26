import OMAReductions.R_oeis_a137998_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a137998_R1_H1_R1_H1_R1.H1 := by
  intro n hle hne hmem _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  omega
