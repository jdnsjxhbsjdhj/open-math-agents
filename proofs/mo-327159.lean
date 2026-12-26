import OMAStatements.S_mo_327159

theorem OMA.solution : type_of% @OMA.S_mo_327159.main := by
  intros
  simp [Complex.ext_iff, pow_two]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith
