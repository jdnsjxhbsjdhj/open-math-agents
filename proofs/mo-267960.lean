import OMAStatements.S_mo_267960
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_267960.main := by
  intro p a hp ha N
  obtain ⟨h1, h2⟩ := abs_le.mp ha
  have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by linarith)
  have hs1 : 1 < Real.sqrt p := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hN : N = p + 1 - a := rfl
  clear_value N
  generalize Real.sqrt p = s at *
  have hsq : 0 < (s - 1) ^ 2 := pow_pos (by linarith) 2
  have key : ∀ x : ℝ, x ≤ 2 * s → 0 < p + 1 - x := fun x hx => by nlinarith
  have hpos : 0 < N := hN ▸ key a h2
  refine ⟨⟨by nlinarith, by nlinarith, hpos⟩, ?_, ?_, ?_, ?_⟩
  · rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hpos.ne']
    linarith
  · intro a₁ a₂ h12 h
    rw [div_le_div_iff₀ (key a₂ h) (key a₁ (h12.trans h))]
    nlinarith [mul_nonneg (sub_nonneg.mpr h12) (by linarith : (0:ℝ) ≤ p - 1)]
  · rw [div_le_div_iff₀ (by linarith) hpos, hN, ← hs]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : (0:ℝ) ≤ s + 1)]
  · rw [div_le_div_iff₀ hpos (by linarith), hN, ← hs]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ a + 2 * s) (by linarith : (0:ℝ) ≤ s - 1)]
