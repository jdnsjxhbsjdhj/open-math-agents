import OMAReductions.R_Erdos385_erdos_385_variants_lb_R1_H2_R1

open Filter Real

theorem OMA.solution : OMA.R_Erdos385_erdos_385_variants_lb_R1_H2_R1.H3 := by
  intro ε hε
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_left
    (C * √2)
  filter_upwards [h.def (half_pos hε), eventually_gt_atTop (1 : ℝ)] with x hx hx₁
  have hx₀ : 0 < x := by linarith
  simp only [Real.norm_eq_abs, ← Real.sqrt_eq_rpow, abs_of_nonneg (sqrt_nonneg x)] at hx
  calc
    _ ≤ log x * (C * √(2*x)) := mul_le_mul_of_nonneg_left (hC _) (log_nonneg hx₁.le)
    _ = C * √2 * log x * √x := by rw [Real.sqrt_mul (by norm_num)]; ring
    _ ≤ ε / 2 * √x * √x :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans hx) (sqrt_nonneg _)
    _ < ε * x := by rw [mul_assoc, Real.mul_self_sqrt hx₀.le]; gcongr; linarith
