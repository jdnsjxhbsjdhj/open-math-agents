import OMAReductions.R_mo_453662_R1

open Filter Asymptotics

theorem OMA.solution : OMA.R_mo_453662_R1.H1 := by
  intro h hpos ho hpoly
  have ho_half : ∀ᶠ x : ℝ in atTop, ‖h x‖ ≤ (1 / 2 : ℝ) * ‖x‖ :=
    ho.bound (by norm_num : (0 : ℝ) < 1 / 2)
  have hpoly2 : ∀ᶠ x : ℝ in atTop, ‖Real.rpow (Real.log x) 2‖ ≤ (1 : ℝ) * ‖h x‖ :=
    (hpoly 2 (by norm_num)).bound (by norm_num : (0 : ℝ) < 1)
  have henv : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ 2 ≤ h x ∧ h x ≤ x / 2 := by
    filter_upwards [eventually_ge_atTop (Real.exp 1), ho_half, hpoly2] with x hx h1 h2
    have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hh_pos : (0 : ℝ) < h x := hpos x hx_pos
    have hrpow2 : Real.rpow (Real.log x) 2 = (Real.log x) ^ 2 := Real.rpow_natCast (Real.log x) 2
    rw [hrpow2, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hh_pos.le, one_mul] at h2
    rw [Real.norm_of_nonneg hh_pos.le, Real.norm_of_nonneg hx_pos.le] at h1
    exact ⟨h2, by linarith⟩
  have hlog_le : ∀ᶠ x : ℝ in atTop, Real.log x ≤ h x := by
    filter_upwards [eventually_ge_atTop (Real.exp 1), henv] with x hx hsq
    have hlog_ge1 : (1 : ℝ) ≤ Real.log x := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) hx
    nlinarith [hsq.1]
  exact ⟨henv, tendsto_atTop_mono' atTop hlog_le Real.tendsto_log_atTop⟩
