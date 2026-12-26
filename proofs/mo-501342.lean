import OMAStatements.S_mo_501342
import Mathlib

open OMA.S_mo_501342 in
theorem OMA.solution : type_of% @OMA.S_mo_501342.main := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro k _ t x y hx hy
    have h1 : dWdx t x y = 0 ↔ x ^ 2 * y = t := by
      unfold dWdx
      rw [sub_eq_zero, eq_div_iff (by positivity), one_mul]
    have h2 : dWdy t x y = 0 ↔ x * y ^ 2 = t := by
      unfold dWdy
      rw [sub_eq_zero, eq_div_iff (by positivity), one_mul]
    rw [h1, h2]
    constructor
    · rintro ⟨a, b⟩
      have hxy : x = y := by
        apply mul_left_cancel₀ (mul_ne_zero hx hy)
        linear_combination a - b
      subst hxy
      exact ⟨rfl, by linear_combination a⟩
    · rintro ⟨rfl, b⟩
      exact ⟨by linear_combination b, by linear_combination b⟩
  · intro k _ t s hs ht
    subst ht
    have hW : lgW (s ^ 3) s s = 3 * s := by
      unfold lgW
      field_simp
      ring
    have hd : (hessW (s ^ 3) s s).det = 3 / s ^ 2 := by
      rw [Matrix.det_fin_two]
      simp only [hessW, Matrix.of_apply]
      field_simp
      ring
    refine ⟨hW, by rw [hW]; ring, hd, fun h3 => ?_⟩
    rw [hd]
    exact div_ne_zero h3 (pow_ne_zero 2 hs)
  · intro k _ t c x y hx hy
    have hxy := mul_ne_zero hx hy
    have key : fiberHomog t c x y 1 = (lgW t x y - c) * (x * y) := by
      unfold fiberHomog lgW
      field_simp
      ring
    rw [key, mul_eq_zero, or_iff_left hxy, sub_eq_zero]
  · intro k _ t c
    refine ⟨?_, ?_, ?_⟩ <;> unfold fiberHomog <;> ring
