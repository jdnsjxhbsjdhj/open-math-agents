import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R1
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R1.H1 := by
  unfold OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R1.H1
  intro h r hr
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have gen : ∀ x y : ℝ, ((k : ℝ) + 1) * |2 * x - y| < 2 * y → |x / y - 1 / 2| < ε := by
    intro x y hxy
    have hk1 : 0 < (k : ℝ) + 1 := by positivity
    have hy : 0 < y := by
      have := mul_nonneg hk1.le (abs_nonneg (2 * x - y))
      linarith
    have e : x / y - 1 / 2 = (2 * x - y) / (2 * y) := by
      field_simp <;> ring
    rw [e, abs_div, abs_of_pos (by positivity : 0 < 2 * y),
      div_lt_iff₀ (by positivity)]
    have h3 : |2 * x - y| < 1 / ((k : ℝ) + 1) * (2 * y) := by
      rw [one_div_mul_eq_div, lt_div_iff₀ hk1]
      nlinarith [hxy]
    exact lt_trans h3 (mul_lt_mul_of_pos_right hk (by positivity))
  obtain ⟨N, hN⟩ := h r hr k
  refine ⟨N, fun H hH => ?_⟩
  rw [Real.dist_eq]
  apply gen
  have hInt := hN H hH
  norm_num only [one_mul] at hInt
  exact_mod_cast hInt
