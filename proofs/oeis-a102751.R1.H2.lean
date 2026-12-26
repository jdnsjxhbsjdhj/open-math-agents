import OMAReductions.R_oeis_a102751_R1

theorem OMA.solution : OMA.R_oeis_a102751_R1.H2 := by
  intro M _ hM
  refine ⟨505, hM.trans_le (by decide), Or.inl rfl, ?_, ?_⟩ <;> norm_num
