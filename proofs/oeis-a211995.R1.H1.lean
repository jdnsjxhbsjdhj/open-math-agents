import OMAReductions.R_oeis_a211995_R1

-- The two inequalities already give closed bounds for interval_cases.
theorem OMA.solution : OMA.R_oeis_a211995_R1.H1 := by
  intro n hn h
  interval_cases n <;> decide +kernel
