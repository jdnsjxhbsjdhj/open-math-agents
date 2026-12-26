import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1_H2_R2

-- Step opg-non-edges-vs-feedback-edge-sets-in-digraphs.R1.H2.R2.H1: hypothesis H1 of reduction opg-non-edges-vs-feedback-edge-sets-in-digraphs.R1.H2.R2
-- Credit: @derek1403
-- The reduction file already proves this saturation statement as saturate.

theorem OMA.solution : OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1_H2_R2.H1 :=
  OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1_H2_R2.saturate
