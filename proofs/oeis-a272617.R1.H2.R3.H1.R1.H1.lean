import OMAReductions.R_oeis_a272617_R1_H2_R3_H1_R1

-- Step oeis-a272617.R1.H2.R3.H1.R1.H1: hypothesis H1 of reduction oeis-a272617.R1.H2.R3.H1.R1
-- Credit: @derek1403
-- The hypotheses n % 6 = 1 and n = 1000 contradict each other, since 1000 % 6 = 4.

theorem OMA.solution : OMA.R_oeis_a272617_R1_H2_R3_H1_R1.H1 := by
  unfold OMA.R_oeis_a272617_R1_H2_R3_H1_R1.H1
  intro n _ h6 _ _ _ hn
  subst hn
  norm_num at h6
