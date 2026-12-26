import OMAStatements.S_mo_72835

-- Credit: @apullin

theorem OMA.solution : type_of% @OMA.S_mo_72835.main := by
  refine ⟨fun p e e₁ hp => ?_, fun p e e₁ hp h => ?_, fun p e e₁ hp => ?_, fun p e₁ hp he => ?_⟩
  · have : 0 < p^2-1 := by nlinarith
    simp only [div_le_iff₀ this, lt_div_iff₀ this]
    constructor <;> constructor <;> intro <;> nlinarith
  · refine ⟨?_, ?_, ?_⟩ <;> rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)] <;> nlinarith [mul_pos (sub_pos.2 hp) (sub_pos.2 h)]
  · have a : p - 1 ≠ 0 := by linarith
    have b : p ^ 2 - 1 ≠ 0 := by nlinarith
    have c : p ^ 2 - p ≠ 0 := by nlinarith
    exact ⟨by field_simp, by field_simp; ring⟩
  · have : 0 < p^2-1 := by nlinarith
    exact ⟨by nlinarith, (div_lt_iff₀ this).2 (by nlinarith)⟩
