import OMAStatements.S_mo_258659

open OMA.S_mo_258659

theorem OMA.solution : type_of% @OMA.S_mo_258659.main := by
  constructor
  · intro B _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y z
      simp [dualMul, add_mul, mul_add, mul_assoc] <;> ac_rfl
    · rintro ⟨x, y⟩
      simp [dualMul]
    · intro x y z
      simp [dualMul, mul_add] <;> ac_rfl
    · intro x y z
      simp [dualMul, add_mul] <;> ac_rfl
    · simp [dualMul]
  · intro G F _ _ φ σ hσ
    constructor
    · intro t a
      simp [MonoidHom.mem_ker, cocycle, hσ]
    · intro t a b
      unfold cocycle
      rw [show t * φ (a * b) = (t * φ a) * φ b by rw [map_mul, mul_assoc]]
      simp only [mul_assoc, inv_mul_cancel_left]
