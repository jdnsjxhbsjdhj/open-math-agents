import OMAStatements.S_mo_404744


theorem OMA.solution : type_of% @OMA.S_mo_404744.main := by
  intro G _ tr frob
  obtain ⟨M, hM⟩ := (Set.finite_range (‖tr ·‖)).bddAbove
  simp [upperBounds] at hM
  exact ⟨M, by grind [norm_nonneg]⟩
