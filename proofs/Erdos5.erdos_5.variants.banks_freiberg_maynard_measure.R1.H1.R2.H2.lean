import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R2

open Filter Real
open scoped Topology

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R2.H2 := by
  intro X Y d hX hd
  have large := hX.eventually (eventually_gt_atTop 1)
  have ratio : Tendsto (fun k => Y k / X k) atTop (𝓝 1) := by
    have h := (hd.mul (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hX)).add
      (tendsto_const_nhds (x := (1 : ℝ)))
    rw [mul_zero, zero_add] at h
    apply h.congr'
    filter_upwards [large] with k hk
    have hx := (lt_trans zero_lt_one hk).ne'
    simp only [Function.comp_apply, id_eq]
    rw [div_mul_div_cancel₀ (Real.log_pos hk).ne',
      sub_div, div_self hx, sub_add_cancel]
  have hr := ratio.log one_ne_zero
  rw [Real.log_one] at hr
  have h := (hr.mul (tendsto_log_atTop.comp hX).inv_tendsto_atTop).add
    (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_mul, zero_add] at h
  have hl : Tendsto (fun k => log (Y k) / log (X k)) atTop (𝓝 1) := by
    apply h.congr'
    filter_upwards [large, ratio.eventually (lt_mem_nhds zero_lt_one)] with k hk hp
    have hx := (lt_trans zero_lt_one hk).ne'
    have hy : Y k ≠ 0 := fun e => hp.ne' (by simp [e])
    simp only [Pi.inv_apply, Function.comp_apply, Real.log_div hy hx, ← div_eq_mul_inv, sub_div,
      div_self (Real.log_pos hk).ne', sub_add_cancel]
  simpa only [inv_div, inv_one] using hl.inv₀ one_ne_zero
