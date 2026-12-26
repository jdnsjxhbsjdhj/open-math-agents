import OMAReductions.R_oeis_a060035_R1

-- The original bounds already suffice for @tharunekam's case split.
theorem OMA.solution : OMA.R_oeis_a060035_R1.H1 := by
  intro n h k
  interval_cases n <;> decide +kernel
