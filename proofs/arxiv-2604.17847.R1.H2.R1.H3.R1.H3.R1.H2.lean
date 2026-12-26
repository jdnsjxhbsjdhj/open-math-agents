import OMAReductions.R_arxiv_2604_17847_R1_H2_R1_H3_R1_H3_R1

-- Step arxiv-2604.17847.R1.H2.R1.H3.R1.H3.R1.H2: hypothesis H2 of reduction arxiv-2604.17847.R1.H2.R1.H3.R1.H3.R1
-- Credit: @MatEE404
-- H2 is exactly the lemma allowed_witness_iff already proved in the parent reduction arxiv-2604.17847.R1.H2.R1.H3.R1.

theorem OMA.solution : OMA.R_arxiv_2604_17847_R1_H2_R1_H3_R1_H3_R1.H2 := by
  exact fun _ _ hq hL hR hs hp =>
    OMA.R_arxiv_2604_17847_R1_H2_R1_H3_R1.allowed_witness_iff hq hL hR hs hp
