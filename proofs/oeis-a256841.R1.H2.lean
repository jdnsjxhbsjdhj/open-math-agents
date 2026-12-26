import OMAReductions.R_oeis_a256841_R1

-- Proof of oeis-a256841.R1.H2: the single witness k = 58 gives 2 * k = 116 > 100,
-- not divisible by 13, and (2 * k)^2 + 28561 = 42017 prime.
theorem OMA.solution : OMA.R_oeis_a256841_R1.H2 := by
  intro M _ hM
  exact ⟨58, by omega, by norm_num, by norm_num⟩
