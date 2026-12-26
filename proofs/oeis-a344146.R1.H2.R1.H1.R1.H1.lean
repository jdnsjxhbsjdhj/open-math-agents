import OMAReductions.R_oeis_a344146_R1_H2_R1_H1_R1

-- Step oeis-a344146.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a344146.R1.H2.R1.H1.R1

theorem OMA.solution : OMA.R_oeis_a344146_R1_H2_R1_H1_R1.H1 := by
  intro n hn h
  exact absurd h.1 (by omega)
