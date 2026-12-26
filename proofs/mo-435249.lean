import OMAStatements.S_mo_435249

-- Credit: @vavo
theorem OMA.solution : type_of% @OMA.S_mo_435249.main := by
  intro R _ n₁ n₂
  refine ⟨?_, ?_, ?_⟩
  · intro A₁ A₂ D₁ D₂ B₁ B₂
    exact ⟨by simp [Matrix.fromBlocks_multiply], Matrix.det_fromBlocks_zero₂₁ _ _ _⟩
  · intro B₁ B₂
    simp [Matrix.fromBlocks_multiply, Matrix.det_fromBlocks_zero₂₁, add_comm B₂ B₁]
  · intro A Ai D Di B hA hD
    simp [Matrix.fromBlocks_multiply, hA, hD]
