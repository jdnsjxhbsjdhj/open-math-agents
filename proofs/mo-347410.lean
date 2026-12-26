import OMAStatements.S_mo_347410

open OMA.S_mo_347410

theorem D (α₁ β₁ α₂ β₂ : Fin 2 → ℝ) : (splitTwoForm α₁ β₁ α₂ β₂).det = (det2 α₁ β₁ * det2 α₂ β₂) ^ 2 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, splitTwoForm, coupleMat, det2]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_347410.main :=
  ⟨fun α₁ β₁ α₂ β₂ => ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [splitTwoForm, coupleMat], by simp [Matrix.det_fin_two, coupleMat, det2]; ring, by simp [pfaff4, splitTwoForm, coupleMat, det2]; ring, D .., by rw [D, ne_eq, sq_eq_zero_iff, mul_eq_zero, not_or]⟩, ⟨by simp [D, det2], by simp [pfaff4, splitTwoForm, coupleMat]⟩, fun g hg => by omega, fun c₁ c₂ => ⟨by ring, fun h1 h2 => by simp [h1, h2]⟩, fun a₁ a₂ h => by rcases h with h | h <;> positivity⟩
