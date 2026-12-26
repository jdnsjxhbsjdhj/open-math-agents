import OMAReductions.R_oeis_a353004_R1

-- Proof of oeis-a353004.R1.H1: for every M in [29, 99], the single witness
-- k = 102 gives 2 * 102^2 + 29 = 20837 = 67 * 311, a product of two odd primes.
theorem OMA.solution : OMA.R_oeis_a353004_R1.H1 := by
  intro M _ hM
  refine ⟨102, 67, 311, by omega, by norm_num, by norm_num, ?_, ?_, by norm_num, by norm_num⟩
  · exact ⟨33, by norm_num⟩
  · exact ⟨155, by norm_num⟩
