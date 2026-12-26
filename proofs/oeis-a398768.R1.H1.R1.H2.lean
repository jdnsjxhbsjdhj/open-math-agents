import OMAReductions.R_oeis_a398768_R1_H1_R1
import Mathlib

/-! A digit `5` divides the digit product, hence `k`; an odd multiple of `5` ends in `5`. -/

theorem OMA.solution : OMA.R_oeis_a398768_R1_H1_R1.H2 := by
  intro k hk _ h5 _ hk5 hdvd
  have := ((List.dvd_prod h5).mul_right _).trans hdvd
  omega
