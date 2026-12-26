import OMAReductions.R_oeis_a253647_R1_H3_R1_H1_R1_H2_R1

-- Step oeis-a253647.R1.H3.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a253647.R1.H3.R1.H1.R1.H2.R1
-- Credit: @derek1403
-- The hypotheses 350 < r and r < 100 contradict each other.

theorem OMA.solution : OMA.R_oeis_a253647_R1_H3_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a253647_R1_H3_R1_H1_R1_H2_R1.H2
  intro r h1 h2
  omega
