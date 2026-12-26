import OMAReductions.R_oeis_a179479_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @wholien
-- The triple in @josephabickel's parent works uniformly up to the upper endpoint.
theorem OMA.solution : OMA.R_oeis_a179479_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro B _ hB
  exact ⟨1481, hB.trans_lt (by decide), by norm_num, by norm_num, by norm_num⟩
