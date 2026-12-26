import OMAReductions.R_oeis_a005385_R2_H1_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a005385_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro m _ hm
  exact ⟨2339, lt_of_le_of_lt hm (by decide), by norm_num, by norm_num⟩
