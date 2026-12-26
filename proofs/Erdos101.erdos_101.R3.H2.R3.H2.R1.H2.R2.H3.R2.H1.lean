import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R2_H3_R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R2_H3_R2.H1 := by
  intro _ _ _ h i j
  simp [Finset.card_union_of_disjoint, add_assoc, *]
