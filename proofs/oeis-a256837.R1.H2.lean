import OMAReductions.R_oeis_a256837_R1

-- Proof of oeis-a256837.R1.H2: the single witness k = 52 gives 2 * k = 104 > 100,
-- not divisible by 3, and (2 * k)^2 + 6561 = 17377 prime.
theorem OMA.solution : OMA.R_oeis_a256837_R1.H2 := by
  intro M _ hM
  exact ⟨52, by omega, by norm_num, by norm_num⟩
