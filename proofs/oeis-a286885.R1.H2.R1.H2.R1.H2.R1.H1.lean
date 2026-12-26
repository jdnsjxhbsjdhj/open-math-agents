import OMAReductions.R_oeis_a286885_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a286885.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a286885.R1.H2.R1.H2.R1.H2.R1
-- Credit: @derek1403
-- The hypotheses n <= 300 and 2200 < n cannot hold together, so the statement holds vacuously.

theorem OMA.solution : OMA.R_oeis_a286885_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a286885_R1_H2_R1_H2_R1_H2_R1.H1
  intro n _ h300 _ h2200
  omega
