import OMAReductions.R_oeis_a023393_R1_H2_R2_H2_R1_H2_R1

-- Step oeis-a023393.R1.H2.R2.H2.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a023393.R1.H2.R2.H2.R1.H2.R1
-- Credit: @iliamanjavidze
-- The reduction proves this hypothesis in its own file, as the public lemma `peak`:
-- the two elementary bounds on 1/(1+12x)^5 for 0 <= x <= 100.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a023393.R1.H2.R2.H2.R1.H2.R1.lean (via the merged reduction)

theorem OMA.solution : OMA.R_oeis_a023393_R1_H2_R2_H2_R1_H2_R1.H2 := by
  exact OMA.R_oeis_a023393_R1_H2_R2_H2_R1_H2_R1.peak
