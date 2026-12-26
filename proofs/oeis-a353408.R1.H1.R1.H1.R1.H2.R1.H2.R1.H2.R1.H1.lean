import OMAReductions.R_oeis_a353408_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @wholien
-- Use the prime from @josephabickel's parent uniformly: (11 + 1511) / 2 = 761.
theorem OMA.solution : OMA.R_oeis_a353408_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N _ hN
  exact ⟨1511, hN.trans_lt (by decide), by norm_num, by norm_num⟩
