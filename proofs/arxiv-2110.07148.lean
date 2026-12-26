import OMAStatements.S_arxiv_2110_07148
import Mathlib

open Complex Real circleIntegral in
theorem OMA.solution : type_of% @OMA.S_arxiv_2110_07148.main := by
  intro q hq
  have h0 : |q| = q := abs_of_pos (by linarith)
  have : (q : ℂ) ≠ 0 := by simp; linarith
  have : (q : ℂ) + 1 ≠ 0 := by norm_cast; linarith
  rw [integral_congr zero_le_one (g := fun z => 2 * π * I * (2 * q / (q + 1)) * (z - 0)⁻¹)]
  swap
  intro w hw
  simp at hw
  simp only [sub_zero, div_eq_mul_inv]
  congr 1
  rw [integral_congr zero_le_one (g := fun z => q * (z - 0)⁻¹ +
      q * (1 - q) / (q + 1) * (z - (q : ℂ)⁻¹ * w)⁻¹ + q * (q - 1) / (q + 1) * (z - q * w)⁻¹),
    integral_add, integral_add]
  any_goals simp only [integral_const_mul, integral_sub_center_inv _ one_ne_zero]
  rw [integral_sub_inv_of_mem_ball (by simp [hw, h0, inv_lt_one_iff₀, hq]),
    (DifferentiableOn.diffContOnCl ?_).circleIntegral_eq_zero zero_le_one]
  any_goals fun_prop (disch := intro x hx h; rw [sub_eq_zero] at h; subst h; simp [closure_ball, hw, h0] at hx <;> linarith)
  field_simp
  ring
  intro z hz
  simp at hz
  have : z ≠ 0 := by rintro rfl; simp at hz
  have : z - q * w ≠ 0 := sub_ne_zero.2 (by rintro rfl; simp [hw, h0] at hz; linarith)
  have : q * z - w ≠ 0 := sub_ne_zero.2 fun h => by simp [← h, h0, hz] at hw; linarith
  simp only [sub_zero]
  field_simp
  ring
  field_simp
