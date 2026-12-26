import OMAReductions.R_oeis_a274507_R1

-- Step oeis-a274507.R1.H2: hypothesis H2 of reduction oeis-a274507.R1
-- Credit: @leonardofz

theorem OMA.solution : OMA.R_oeis_a274507_R1.H2 := by
  intro M _ hM
  exact ⟨5051, by omega, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
