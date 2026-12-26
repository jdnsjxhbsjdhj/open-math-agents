import OMAStatements.S_mo_408681
import Mathlib

open OMA.S_mo_408681 in
theorem OMA.solution : type_of% @OMA.S_mo_408681.main := by
  intro K _ s t F l
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    have h₃ := h 3
    simp [arrows] at h₀ h₁
    have d (x y : K) : F (x, y) = (x * l 0, y * l 1) := by
      rw [show (x, y) = x • ((1, 0) : K × K) + y • ((0, 1) : K × K) by simp, map_add, map_smul,
        map_smul, h₀, h₁]
      simp
    simp [arrows, d] at h₂ h₃
    exact ⟨l 2, mul_eq_mul_left_iff.1 (by grind), fun ⟨x, y⟩ => by simp [d, h₂, mul_comm],
      fun i => by fin_cases i <;> grind⟩
  · rintro ⟨c, rfl | rfl, hF, hl⟩ i <;> simp [hF, hl]
