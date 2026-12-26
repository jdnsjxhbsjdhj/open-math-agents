import OMAStatements.S_mo_487717
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487717.main := by
  intro H V _ _ _ _ _ R
  constructor
  · intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have h1 := h 0 v (fun e => hv (Prod.ext_iff.mp e).2)
    rw [inner_zero_left, zero_add] at h1
    exact pos_of_mul_pos_left h1 real_inner_self_nonneg
  · intro hR ξ η hne
    have h1 : 0 ≤ @inner ℝ H _ ξ ξ := real_inner_self_nonneg
    have h2 : 0 ≤ @inner ℝ V _ η η := real_inner_self_nonneg
    by_cases hη : η = 0
    · have hξ : ξ ≠ 0 := fun e => hne (by rw [e, hη])
      have h3 : 0 < @inner ℝ H _ ξ ξ := real_inner_self_pos.mpr hξ
      have h4 := mul_nonneg hR.le h2
      linarith
    · have h3 : 0 < @inner ℝ V _ η η := real_inner_self_pos.mpr hη
      have h4 := mul_pos hR h3
      linarith
