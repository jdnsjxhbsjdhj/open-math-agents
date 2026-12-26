import OMAStatements.S_mo_355093
/-- Finite check over all 16 characters: some nonzero mask has degree 4 and all nonzero masks have degree at least 4. -/
theorem OMA.solution : type_of% @OMA.S_mo_355093.main := by
  refine ⟨?_, ?_⟩
  · show ∃ t : Fin 16, t ≠ 0 ∧ OMA.S_mo_355093.componentDegree t = 4
    decide +kernel
  · rintro d ⟨t, ht, rfl⟩
    revert t
    decide +kernel
