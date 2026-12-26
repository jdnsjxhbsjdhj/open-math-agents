import OMAStatements.S_mo_232230
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232230.main := by
  intro R _ _ x y a hx h hax hay
  obtain ⟨b, rfl⟩ := hax
  obtain ⟨c, rfl⟩ := hay
  obtain ⟨d, hd⟩ := h b ⟨c, by ring⟩
  have hb : b ≠ 0 := right_ne_zero_of_mul hx
  exact IsUnit.of_mul_eq_one d (mul_left_cancel₀ hb (by linear_combination -hd))
