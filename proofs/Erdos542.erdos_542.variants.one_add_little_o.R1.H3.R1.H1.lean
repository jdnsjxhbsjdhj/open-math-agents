import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H3_R1

open Filter Finset
open scoped Topology

theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H3_R1.H1 := by
  let tail (d n : ℕ) := (Icc 1 n).filter (fun m => n < d * m)
  let f (m : ℕ) : ℝ := (m : ℝ)⁻¹
  have lim (d : ℕ) (hd : 0 < d) :
      Tendsto (fun n => ∑ m ∈ tail d n, f m) atTop (𝓝 (Real.log d)) := by
    have dp : (0 : ℝ) < d := by exact_mod_cast hd
    have nt : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have dt : Tendsto (fun n : ℕ => n / d) atTop atTop := by
      simpa only [Function.comp_def, Nat.floor_div_natCast, Nat.floor_natCast] using
        tendsto_nat_floor_atTop.comp (nt.atTop_div_const dp)
    have rt : Tendsto (fun n : ℕ => ((n / d : ℕ) : ℝ) / n) atTop (𝓝 (1 / (d : ℝ))) := by
      simpa only [Function.comp_def, one_div, inv_mul_eq_div, Nat.floor_div_natCast,
        Nat.floor_natCast] using (tendsto_nat_floor_mul_div_atTop
          (show 0 ≤ (d : ℝ)⁻¹ by positivity)).comp nt
    have h := (Real.tendsto_harmonic_sub_log.sub
      (Real.tendsto_harmonic_sub_log.comp dt)).sub (rt.log (by positivity))
    rw [sub_self, zero_sub, one_div, Real.log_inv, neg_neg] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0, dt.eventually (eventually_gt_atTop 0)] with n hn hq
    change 0 < n / d at hq
    have part : (Icc 1 n).filter (fun m => ¬ n < d * m) = Icc 1 (n / d) := by
      ext m
      simp only [mem_filter, mem_Icc, not_lt, Nat.le_div_iff_mul_le hd, mul_comm m d]
      have := Nat.div_le_self n d
      have aux := Nat.le_div_iff_mul_le hd (x := m) (y := n)
      grind [Nat.mul_comm]
    have s := sum_filter_add_sum_filter_not (Icc 1 n) (fun m => n < d * m) f
    rw [part] at s
    simp only [Function.comp_apply, Real.log_div (by positivity : ((n / d : ℕ) : ℝ) ≠ 0)
      (by positivity : (n : ℝ) ≠ 0), harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
      Rat.cast_natCast, tail, f] at *
    linarith
  have h := ((lim 2 (by decide)).add (lim 3 (by decide))).div_const 2
  push_cast at h
  rw [show (Real.log 2 + Real.log 3) / 2 = Real.log 2 + Real.log (3 / 2) / 2 by
    rw [Real.log_div (by norm_num) (by norm_num)]; ring] at h
  apply h.congr
  intro n
  have sub : (tail 3 n).filter (fun m => n < 2 * m) = tail 2 n := by
    ext m
    simp only [tail, mem_filter, mem_Icc]
    omega
  dsimp only
  rw [← sub, sum_filter, ← sum_add_distrib, sum_div]
  apply sum_congr rfl
  intro m _
  by_cases hm : n < 2 * m <;>
    simp [hm, f, mul_inv_rev] <;> ring
