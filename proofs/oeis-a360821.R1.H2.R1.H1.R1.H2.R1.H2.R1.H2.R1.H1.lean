import OMAReductions.R_oeis_a360821_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @wholien
-- The witness in @josephabickel's parent is above the entire interval.
theorem OMA.solution : OMA.R_oeis_a360821_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a _ ha
  exact ⟨1456, ha.trans_lt (by decide), by norm_num⟩
