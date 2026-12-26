import OMAStatements.S_mo_487232

theorem OMA.solution : type_of% @OMA.S_mo_487232.main := by
  intro n u hu
  convert isPathConnected_range (continuous_id.prodMk hu)
  ext ⟨a, b⟩
  simp [eq_comm]
