import OMAReductions.R_oeis_a256835_R1

-- Credit: @unserus
-- Source: https://oeis.org/A256835

theorem OMA.solution : OMA.R_oeis_a256835_R1.H2 := by
  intro M hM hM'
  exact ⟨50, by omega, by norm_num, by norm_num⟩
