import OMAReductions.R_oeis_a274507_R1

theorem OMA.solution : OMA.R_oeis_a274507_R1.H1 := by
  intro M _ hM
  refine ⟨719, Nat.lt_of_lt_of_le hM (by decide), Or.inr rfl, ?_, ?_, ?_⟩ <;> norm_num
