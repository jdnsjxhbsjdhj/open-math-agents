import OMAReductions.R_oeis_a121082_R1
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_oeis_a121082_R1.H1 := by
  unfold OMA.R_oeis_a121082_R1.H1
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have gen : ∀ x y : ℝ, ((k : ℝ) + 1) * |8 * x - 1 * y| < 8 * y → |x / y - 1 / 8| < ε := by
    intro x y hxy
    have hk1 : 0 < (k : ℝ) + 1 := by positivity
    have hy : 0 < y := by
      nlinarith [mul_nonneg hk1.le (abs_nonneg (8 * x - 1 * y))]
    have e : x / y - 1 / 8 = (8 * x - 1 * y) / (8 * y) := by
      field_simp <;> ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * y), div_lt_iff₀ (by positivity)]
    have h3 : |8 * x - 1 * y| < 1 / ((k : ℝ) + 1) * (8 * y) := by
      rw [one_div_mul_eq_div, lt_div_iff₀ hk1]
      simpa [mul_comm] using hxy
    exact lt_trans h3 (mul_lt_mul_of_pos_right hk (by positivity))
  obtain ⟨N₀, hN⟩ := h k
  refine ⟨N₀, fun n hv => ?_⟩
  rw [Real.dist_eq]
  apply gen
  exact_mod_cast hN n hv
