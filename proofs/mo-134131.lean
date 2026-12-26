import OMAStatements.S_mo_134131
theorem OMA.solution : type_of% @OMA.S_mo_134131.main := by
  intro x y h hx
  have h1 : 1 + x ≠ 0 := fun h0 => hx (by linarith)
  refine ⟨y / (1 + x), ?_, ?_⟩ <;> field_simp
  · nlinarith
  · linear_combination y * h
