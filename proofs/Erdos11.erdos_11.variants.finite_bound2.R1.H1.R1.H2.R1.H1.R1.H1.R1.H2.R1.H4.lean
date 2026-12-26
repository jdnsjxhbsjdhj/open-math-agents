import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Step Erdos11.erdos_11.variants.finite_bound2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H4
-- Credit: @wholien
-- Check the sieve masks for blocks 2308 through 3075 in the kernel.
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro i
  fin_cases i <;> decide +kernel
