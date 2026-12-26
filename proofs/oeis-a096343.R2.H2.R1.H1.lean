import OMAReductions.R_oeis_a096343_R2_H2_R1

-- Credit: @vavo

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a096343_R2_H2_R1.H1 := by
  intro n _ hn _
  refine ⟨363, by omega, by decide, ?_⟩
  decide +kernel
