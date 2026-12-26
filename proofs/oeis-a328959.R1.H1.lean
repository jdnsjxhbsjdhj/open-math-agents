import OMAReductions.R_oeis_a328959_R1

-- Step oeis-a328959.R1.H1: hypothesis H1 of reduction oeis-a328959.R1
-- Credit: @StarExplorerWorldDestroyer
-- H1 := a 1 = -1

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a328959_R1.H1 := by
  unfold OMA.R_oeis_a328959_R1.H1
  decide +kernel
