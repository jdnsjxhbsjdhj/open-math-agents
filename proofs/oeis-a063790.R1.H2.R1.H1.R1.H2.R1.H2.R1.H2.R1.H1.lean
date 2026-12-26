import OMAReductions.R_oeis_a063790_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @wholien
-- The twin pair in @josephabickel's parent starts just above the endpoint.
theorem OMA.solution : OMA.R_oeis_a063790_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro B _ hB
  exact ⟨1451, Nat.lt_succ_of_le hB, by norm_num, by norm_num⟩
