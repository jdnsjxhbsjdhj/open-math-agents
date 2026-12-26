import OMAStatements.S_mo_195220
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_195220.main := by
  intro R _ m
  refine ⟨?_, ?_⟩
  · dsimp only
    exact ⟨fun ⟨a, b⟩ ↦ rfl, fun ⟨a, b⟩ ↦ by simp [Prod.mk.injEq, eq_comm]⟩
  · dsimp only
    have hmul_inv : ∀ u : Matrix.GeneralLinearGroup (Fin m) R, u.1 * u⁻¹.1 = 1 :=
      fun u ↦ congrArg Units.val (mul_inv_cancel u)
    have hinv_mul : ∀ u : Matrix.GeneralLinearGroup (Fin m) R, u⁻¹.1 * u.1 = 1 :=
      fun u ↦ congrArg Units.val (inv_mul_cancel u)
    refine ⟨by simp, ?_, ?_, ?_, ?_⟩
    · rintro ⟨A₁, B₁⟩ ⟨h1, h1'⟩ ⟨A₂, B₂⟩ ⟨h2, h2'⟩
      constructor
      · rw [Matrix.transpose_mul]
        calc A₁ * A₂ * (B₂.transpose * B₁.transpose)
            = A₁ * (A₂ * B₂.transpose) * B₁.transpose := by simp only [Matrix.mul_assoc]
          _ = A₁ * B₁.transpose := by rw [h2, Matrix.mul_one]
          _ = 1 := h1
      · rw [Matrix.transpose_mul]
        calc B₂.transpose * B₁.transpose * (A₁ * A₂)
            = B₂.transpose * (B₁.transpose * A₁) * A₂ := by simp only [Matrix.mul_assoc]
          _ = B₂.transpose * A₂ := by rw [h1', Matrix.mul_one]
          _ = 1 := h2'
    · rintro ⟨A, B⟩ ⟨h1, h2⟩
      exact ⟨by simpa using h2, by simpa using h1⟩
    · intro u
      exact ⟨by simpa using hmul_inv u, by simpa using hinv_mul u⟩
    · rintro ⟨A, B⟩ ⟨h1, h2⟩
      refine ⟨⟨A, B.transpose, h1, h2⟩, ⟨rfl, ?_⟩, fun u ⟨hu1, _⟩ ↦ ?_⟩
      · change B.transpose.transpose = B; simp
      · exact Units.ext hu1
