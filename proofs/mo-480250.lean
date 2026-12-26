import OMAStatements.S_mo_480250

theorem OMA.solution : type_of% @OMA.S_mo_480250.main := by
  rintro ⟨F, -, h⟩
  have := congr(($h).eval 0)
  simp at this
  nlinarith
