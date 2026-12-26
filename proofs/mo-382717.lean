import OMAStatements.S_mo_382717
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_382717.main := by
  intro γ ω₀ δ β f a Ψ hγ hω ha h1 h2
  set D := δ + (3 * β * a ^ 2) / (8 * ω₀) with hD
  have hc : D * a = f / (2 * ω₀) * Real.cos Ψ := by
    rw [show D = f / (2 * ω₀ * a) * Real.cos Ψ by linarith]; field_simp
  have K : (γ ^ 2 + D ^ 2) * a ^ 2 = (f / (2 * ω₀)) ^ 2 := by
    linear_combination -(γ * a + f / (2 * ω₀) * Real.sin Ψ) * h1 +
      (D * a + f / (2 * ω₀) * Real.cos Ψ) * hc + (f / (2 * ω₀)) ^ 2 * Real.sin_sq_add_cos_sq Ψ
  have hF : |f| / (2 * ω₀ * γ) = |f / (2 * ω₀)| / γ := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * ω₀)]; field_simp
  have hγa : 0 ≤ γ * a := by positivity
  have hsq : (γ * a) ^ 2 + (D * a) ^ 2 = |f / (2 * ω₀)| ^ 2 := by rw [sq_abs, ← K]; ring
  have hF0 := abs_nonneg (f / (2 * ω₀))
  refine ⟨K, ?_, ?_⟩
  · rw [hF, le_div_iff₀ hγ, mul_comm]
    nlinarith [sq_nonneg (D * a)]
  · rw [hF, eq_div_iff hγ.ne', mul_comm]
    constructor
    · intro he
      rw [he] at hsq
      have hD0 := (mul_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
        (by linarith : (D * a) ^ 2 = 0))).resolve_right ha.ne'
      rw [hD] at hD0; rw [neg_div]; linarith
    · intro hδ
      have hD0 : D = 0 := by rw [hD, hδ]; ring
      rw [hD0] at hsq
      exact le_antisymm (by nlinarith) (by nlinarith)
