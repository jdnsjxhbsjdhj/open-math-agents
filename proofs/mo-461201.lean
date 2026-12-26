import OMAStatements.S_mo_461201

open OMA.S_mo_461201

theorem OMA.solution : type_of% @OMA.S_mo_461201.main := by
  intro n A a b hA _ _
  constructor
  · rintro ⟨P, hp, e⟩
    have d := congrArg Matrix.det e
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_smul] at d
    simp only [Fintype.card_fin, pow_one, Matrix.det_one, mul_one] at d
    rw [mul_comm _ P.det] at d
    exact mul_right_cancel₀ hA (mul_left_cancel₀ hp d)
  · rintro rfl
    exact ⟨1, by simp, by simp⟩
