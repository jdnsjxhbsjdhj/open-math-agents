import OMAStatements.S_mo_133450
import Mathlib

-- Complete the square: exp(-u^2/4 - x u) = exp(x^2) exp(-(u + 2x)^2 / 4). Pull out exp(x^2), shift
-- the integral by 2x and use the Gaussian integral ∫ exp(-u^2/4) = sqrt(4π). Same argument as the
-- merged proof.

theorem OMA.solution : type_of% @OMA.S_mo_133450.main := fun x => by
  simp_rw [fun u : ℝ => show Real.exp (-(u ^ 2) / 4 - x * u) = Real.exp (x ^ 2) * Real.exp (-(1 / 4 : ℝ) * (u + 2 * x) ^ 2) by rw [← Real.exp_add]; ring_nf]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add_right_eq_self (fun v : ℝ => Real.exp (-(1 / 4 : ℝ) * v ^ 2)) (2 * x), integral_gaussian, show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring]
  field_simp [(Real.sqrt_pos.2 (by positivity) : 0 < Real.sqrt (4 * Real.pi)).ne']
