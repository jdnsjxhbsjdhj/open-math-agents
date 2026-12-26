import OMAReductions.R_mo_145817_R1

-- Step mo-145817.R1.H1: twin prime witness 1019, 1021 (k = 170) for 101 ≤ N < 1000
-- Credit: @leonardofz

theorem OMA.solution : OMA.R_mo_145817_R1.H1 := by
  intro N _ hN
  refine ⟨170, by omega, by omega, by omega, ?_, ?_⟩
  · norm_num
  · norm_num
