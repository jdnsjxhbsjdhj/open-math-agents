import OMAReductions.R_oeis_a064097_R2
import Mathlib

open Real in
theorem OMA.solution : OMA.R_oeis_a064097_R2.H2 := by
  unfold OMA.R_oeis_a064097_R2.H2
  intro a ha u v hu hv h1 h2
  rw [ha u v hu hv]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity)]
  linarith
