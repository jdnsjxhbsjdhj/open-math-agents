import OMAReductions.R_oeis_a055023_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a055023_R1_H2_R1.H1 := by
  intro n hn1 hn10 hdvd
  interval_cases n <;> revert hdvd <;> decide
