import OMAReductions.R_Erdos5_erdos_5_variants_pintz_R1_H1_R2

open Filter Real
open scoped Topology

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_pintz_R1_H1_R2.H2 := by
  intro x y hx h
  have hy : Tendsto y atTop atTop := tendsto_atTop_mono (fun k => (h k).1) hx
  have hz : Tendsto (fun k => log 2 / log (y k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp hy)
  have lower := (tendsto_const_nhds (x := (1 : ℝ))).sub hz
  rw [sub_zero] at lower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds ?_ ?_
  · filter_upwards [hx.eventually (eventually_gt_atTop 1)] with k hk
    have hp := log_pos (hk.trans_le (h k).1)
    have hx0 : 0 < x k := zero_lt_one.trans hk
    have hb := log_le_log (hx0.trans_le (h k).1) (h k).2
    rw [log_mul (by norm_num) hx0.ne'] at hb
    rw [le_div_iff₀ hp, sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
    linarith
  · filter_upwards [hx.eventually (eventually_gt_atTop 1)] with k hk
    exact (div_le_one (log_pos (hk.trans_le (h k).1))).2
      (log_le_log (zero_lt_one.trans hk) (h k).1)
