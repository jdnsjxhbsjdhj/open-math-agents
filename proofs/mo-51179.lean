import OMAStatements.S_mo_51179

open OMA.S_mo_51179

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_51179.main) := by
  intro h
  have := h (E := ℝ) ⟨{0}, ∅⟩ 0 rfl
  simp at this
