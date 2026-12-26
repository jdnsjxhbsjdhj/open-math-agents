import OMAReductions.R_oeis_a256777_R1

-- Proof of oeis-a256777.R1.H2: the single witness k = 54 gives 2 * k = 108 > 100,
-- not divisible by 5, and (2 * k)^2 + 625 = 12289 prime.
theorem OMA.solution : OMA.R_oeis_a256777_R1.H2 := by
  intro M _ hM
  exact ⟨54, by omega, by norm_num, by norm_num⟩
