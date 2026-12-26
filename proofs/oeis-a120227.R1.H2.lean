import OMAReductions.R_oeis_a120227_R1

theorem OMA.solution : OMA.R_oeis_a120227_R1.H2 := by
  intro M _ hM
  refine ⟨104, hM.trans_le (by decide), Or.inr rfl, ?_, ?_⟩ <;> norm_num
