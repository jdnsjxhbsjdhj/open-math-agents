import OMAReductions.R_arxiv_2503_08975_R1

-- Step arxiv-2503.08975.R1.H3: hypothesis H3 of reduction arxiv-2503.08975.R1
-- Credit: @StarExplorerWorldDestroyer
-- H3 := remaining.card = 30

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_arxiv_2503_08975_R1.H3 := by
  unfold OMA.R_arxiv_2503_08975_R1.H3
  decide +kernel
