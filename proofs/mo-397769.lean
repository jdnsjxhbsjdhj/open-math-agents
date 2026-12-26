import OMAStatements.S_mo_397769

open CategoryTheory OMA.S_mo_397769

theorem OMA.solution : type_of% @OMA.S_mo_397769.main := by
  intro A B C D _ _ _ _ δ ε pull t₀ t₁ d comm tr sur inj y h
  obtain ⟨x, hx⟩ := h
  obtain ⟨a, ha⟩ := sur (t₀ x)
  change d • a = t₀ x at ha
  refine ⟨a, inj ?_⟩
  change d • δ a = d • y
  rw [← map_nsmul, ha, comm, hx, tr]
