import OMAReductions.R_mo_145817_R1

-- Step mo-145817.R1.H2: twin prime witness 10007, 10009 (k = 1668) for 1000 ≤ N < 10000
-- Credit: @leonardofz

theorem OMA.solution : OMA.R_mo_145817_R1.H2 := by
  intro N _ hN
  refine ⟨1668, by omega, by omega, by omega, ?_, ?_⟩
  · norm_num
  · norm_num
