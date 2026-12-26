import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2

-- Credit: @parton69. The small-order reduction is due to @dogaozden.
theorem OMA.solution : OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2.H1 := by
  intro V _ G hT hN
  refine ⟨∅, by simp [Finset.card_empty]; positivity, ?_⟩
  have hd : G.deleteEdges ((∅ : Finset (Sym2 V)) : Set (Sym2 V)) = G := by
    rw [Finset.coe_empty, SimpleGraph.deleteEdges_empty]
  rw [hd]
  intro v c hc
  have hl := hc.three_le_length
  have hu := hc.isPath_tail.length_lt
  rw [SimpleGraph.Walk.length_tail] at hu
  have hn : c.length ≠ 3 := by
    intro e
    obtain ⟨s, hs⟩ := G.is3Clique_iff_exists_cycle_length_three.mpr ⟨v, c, hc, e⟩
    exact hT s hs
  have h : c.length = 4 := by omega
  rw [h]
  decide
