import OMAReductions.R_oeis_a257231_R1_H1_R1_H1_R1

open OMA.S_oeis_a257231
open OMA.R_oeis_a257231_R1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a257231_R1_H1_R1_H1_R1.H1 := by
  intro p hlo hhi hp hcross
  rw [at_prime p hp]
  let ps : List ℕ := [1000507, 1001017]
  exact cover 1000003 p ps (by decide +kernel) hlo (by change p < 1001017; omega)
