import OMAStatements.S_mo_304469

theorem OMA.solution : type_of% @OMA.S_mo_304469.main := by
  intro X _ μ ν φ h f
  simp [h.integral_comp', ← h.map_eq, h.1]
