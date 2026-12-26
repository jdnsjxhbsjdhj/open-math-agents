import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R3
-- Step opg-non-edges-vs-feedback-edge-sets-in-digraphs.R3.H3: hypothesis H3 of reduction R3
-- Credit: @lennyRug
-- Tournament case: with no non-edges and no directed cycle of length at most 3 the digraph is
-- already acyclic (lemma tournament_acyclic of the reduction), so the empty arc set works.

open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs
  OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R3 in
theorem OMA.solution : OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R3.H3 := by
  intro V _ _ G _ hcyc hzero
  refine ⟨∅, by simp, ?_, by simp⟩
  intro m c hc
  exact tournament_acyclic G hcyc hzero m c
    ⟨hc.1, hc.2.1, fun i => (hc.2.2 i).1⟩
