import OMAStatements.S_mo_259112

open Filter Set MeasureTheory
open scoped Topology Interval

theorem OMA.solution : type_of% @OMA.S_mo_259112.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro κ t hκ hd hpos
    let g := fun s : ℝ => s * deriv κ s
    have hg : DifferentiableAt ℝ g (Real.exp t) := differentiableAt_id.mul hd
    have he : Tendsto Real.exp (𝓝 t) (𝓝 (Real.exp t)) :=
      Real.continuous_exp.continuousAt
    have heq : deriv (fun u : ℝ => κ (Real.exp u)) =ᶠ[𝓝 t]
        fun u => g (Real.exp u) := by
      filter_upwards [he.eventually hκ] with u hu
      change deriv (κ ∘ Real.exp) u = _
      rw [(hu.hasDerivAt.comp u (Real.hasDerivAt_exp u)).deriv]
      exact mul_comm _ _
    rw [heq.deriv_eq]
    change 0 ≤ deriv (g ∘ Real.exp) t
    rw [(hg.hasDerivAt.comp t (Real.hasDerivAt_exp t)).deriv]
    have hp := Real.exp_pos t
    have hn : 0 ≤ deriv g (Real.exp t) :=
      nonneg_of_mul_nonneg_right hpos (inv_pos.mpr hp)
    exact mul_nonneg hn hp.le
  · intro k
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have hn : 2 * k + 1 + 1 ≠ 0 := by omega
    simp only [one_pow, zero_pow hn, sub_zero, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    field_simp <;> ring
  · intro k α hα
    let p : ℝ := 2 * ((k : ℝ) - α) + 2
    have hp : 0 < p := by dsimp [p]; linarith
    have ha : Tendsto (fun ε : ℝ => ε ^ p) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
      simpa [Real.zero_rpow hp.ne'] using
        (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.mono_left nhdsWithin_le_nhds
    have hb : Tendsto (fun ε : ℝ => 2 * ((1 - ε ^ p) / p))
        (𝓝[>] 0) (𝓝 (1 / ((k : ℝ) + 1 - α))) := by
      convert (tendsto_const_nhds (x := (2 : ℝ))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub ha |>.div_const p) using 1
      dsimp [p]
      field_simp
      <;> ring
    apply hb.congr'
    have hr : (-1 : ℝ) < 2 * ((k : ℝ) - α) + 1 := by linarith
    exact Eventually.of_forall fun ε => by
      dsimp only
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hr), Real.one_rpow]
      have hsum : 2 * ((k : ℝ) - α) + 1 + 1 = p := by dsimp [p]; ring
      rw [hsum]
  · have hl := Real.tendsto_log_nhdsGT_zero
    have hm : Tendsto (fun ε : ℝ => -(Real.log ε)) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp hl
    have ht : Tendsto (fun ε : ℝ => 2 * -(Real.log ε)) (𝓝[>] 0) atTop :=
      hm.const_mul_atTop (by norm_num)
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε hε hε₁
    have hz : (0 : ℝ) ∉ uIcc ε 1 := by
      rw [uIcc_of_le (le_of_lt hε₁)]
      exact fun h => (not_le_of_gt hε) h.1
    rw [intervalIntegral.integral_const_mul, integral_inv hz, one_div, Real.log_inv]
  · intro f hf
    let b := 2 * Real.pi
    have hb : 0 < b := by dsimp [b]; positivity
    change (∫ θ in (0 : ℝ)..b, f θ) ^ 2 ≤ b * ∫ θ in (0 : ℝ)..b, f θ ^ 2
    let a := (∫ θ in (0 : ℝ)..b, f θ) / b
    have h2 : IntervalIntegrable (fun x => f x ^ 2) volume 0 b :=
      (hf.pow 2).intervalIntegrable _ _
    have h3 : IntervalIntegrable (fun x => 2 * a * f x) volume 0 b :=
      (continuous_const.mul hf).intervalIntegrable _ _
    have h4 : IntervalIntegrable (fun _ : ℝ => a ^ 2) volume 0 b :=
      continuous_const.intervalIntegrable _ _
    have h : 0 ≤ ∫ θ in (0 : ℝ)..b, (f θ ^ 2 - 2 * a * f θ) + a ^ 2 :=
      intervalIntegral.integral_nonneg hb.le (fun x _ => by nlinarith [sq_nonneg (f x - a)])
    rw [intervalIntegral.integral_add (h2.sub h3) h4, intervalIntegral.integral_sub h2 h3,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at h
    have ha : a * b = ∫ θ in (0 : ℝ)..b, f θ := div_mul_cancel₀ _ hb.ne'
    rw [← ha]
    rw [← ha] at h
    simp only [sub_zero, smul_eq_mul] at h
    nlinarith [mul_nonneg hb.le h]
