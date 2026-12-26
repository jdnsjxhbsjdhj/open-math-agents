import OMAReductions.R_oeis_a002387_R1_H2_R1
import Mathlib

open Real

theorem OMA.solution : OMA.R_oeis_a002387_R1_H2_R1.H1 := by
  intro k hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hden : (0 : ℝ) < 24 * (k : ℝ) ^ 2 - 1 := by linarith
  have hden0 : (0 : ℝ) < 24 * (k : ℝ) ^ 2 := by positivity
  let t : ℝ := 1 / (24 * (k : ℝ) ^ 2)
  have h1mt : 0 < 1 - t := by
    dsimp [t]
    rw [sub_pos, div_lt_one hden0]
    linarith
  have hexp_neg : 1 - t ≤ exp (-t) := by
    have := add_one_le_exp (-t)
    linarith
  have hprod : (1 - t) * exp t ≤ 1 := by
    calc
      (1 - t) * exp t ≤ exp (-t) * exp t :=
        mul_le_mul_of_nonneg_right hexp_neg (exp_pos t).le
      _ = exp (-t + t) := (exp_add (-t) t).symm
      _ = 1 := by simp
  have hexp_ub : exp t ≤ 1 / (1 - t) := by
    rw [le_div_iff₀ h1mt, mul_comm]
    exact hprod
  have hrat : 1 / (1 - t) = 1 + 1 / (24 * (k : ℝ) ^ 2 - 1) := by
    dsimp [t]
    field_simp [hden.ne', hden0.ne']
    ring
  have hkpos : (0 : ℝ) ≤ (k : ℝ) + 1 / 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left (hexp_ub.trans_eq hrat) hkpos
  dsimp [t] at hmul
  linarith [show ((k : ℝ) + 1 / 2) * (1 + 1 / (24 * (k : ℝ) ^ 2 - 1)) =
    (k : ℝ) + 1 / 2 + ((k : ℝ) + 1 / 2) / (24 * (k : ℝ) ^ 2 - 1) by ring]
