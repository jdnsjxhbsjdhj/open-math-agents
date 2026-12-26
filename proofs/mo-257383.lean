import OMAStatements.S_mo_257383

open OMA.S_mo_257383

theorem OMA.solution : type_of% @OMA.S_mo_257383.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro B F _ _ nrd E
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro b hb
      change nrd b = 1 at hb
      change nrd b ∈ E
      rw [hb]
      exact E.one_mem
    · rintro y ⟨g, rfl⟩
      exact g.property
    · exact QuotientGroup.kerLift_injective _
  · intro M
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  · intro q
    exact ⟨Quaternion.normSq_nonneg, Quaternion.normSq_eq_zero, fun r =>
      map_mul Quaternion.normSq q r⟩
