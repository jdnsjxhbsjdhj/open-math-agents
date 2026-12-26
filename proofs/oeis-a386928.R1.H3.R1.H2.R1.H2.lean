import OMAReductions.R_oeis_a386928_R1_H3_R1_H2_R1

-- Step oeis-a386928.R1.H3.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a386928.R1.H3.R1.H2.R1
-- Credit: @chrisneeley
-- Vacuous: no n satisfies both 360 < n and n ≤ 87.

theorem OMA.solution : OMA.R_oeis_a386928_R1_H3_R1_H2_R1.H2 := by
  intro n h1 h2
  omega
