import OMAStatements.S_mo_345763
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_345763.main := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    have hpu : Real.pi * u ≠ 0 := mul_ne_zero Real.pi_ne_zero hu
    have hsin : |Real.sin (Real.pi * u)| ≤ |Real.pi * u| := Real.abs_sin_le_abs
    have hfrac : |Real.sin (Real.pi * u) / (Real.pi * u)| ≤ 1 := by
      rw [abs_div, div_le_one (abs_pos.mpr hpu)]
      exact hsin
    have hsq : (Real.sin (Real.pi * u) / (Real.pi * u)) ^ 2 ≤ 1 := by
      calc (Real.sin (Real.pi * u) / (Real.pi * u)) ^ 2
          = |Real.sin (Real.pi * u) / (Real.pi * u)| ^ 2 := (sq_abs _).symm
        _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hfrac 2
        _ = 1 := one_pow 2
    exact ⟨by linarith, by nlinarith [sq_nonneg (Real.sin (Real.pi * u) / (Real.pi * u))]⟩
  · intro u
    simp [mul_neg, Real.sin_neg, neg_div_neg_eq]
  · intro u hu
    have hpu : 0 < (Real.pi * u) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero Real.pi_ne_zero hu)
    rw [div_pow]
    have hle : Real.sin (Real.pi * u) ^ 2 / (Real.pi * u) ^ 2 ≤ 1 / (Real.pi * u) ^ 2 :=
      div_le_div_of_nonneg_right (Real.sin_sq_le_one _) hpu.le
    linarith
