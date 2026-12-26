import OMAStatements.S_mo_496997

open CategoryTheory OMA.S_mo_496997

theorem OMA.solution : type_of% @OMA.S_mo_496997.main := by
  intro C _ _ M _ ev u hu hz hs hn h
  obtain ⟨X, hx⟩ := hn
  obtain ⟨g, hg⟩ := h
  specialize hs u g X
  rw [hg, hu] at hs
  obtain ⟨i, p, hip⟩ := hs
  apply hx
  rw [← hip, ← CategoryTheory.Category.comp_id i, hz]
  simp
