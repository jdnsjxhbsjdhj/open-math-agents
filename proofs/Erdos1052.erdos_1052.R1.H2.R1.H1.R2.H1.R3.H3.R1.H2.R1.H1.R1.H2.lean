-- Credit: @adammcarter
-- Source: https://www.erdosproblems.com/1052

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H2_R1_H1_R1.H2 := by
  intro q hq
  refine ⟨0, ?_⟩
  intro n hn h2 hd hs S hS hlt
  omega
