import OMAStatements.S_mo_499743

open Filter Topology

private lemma tendsto_lp_norm_le {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    Tendsto (fun q : ℝ => (x ^ q + y ^ q) ^ (1 / q)) atTop (𝓝 x) := by
  have hx : 0 ≤ x := hy.trans hyx
  rcases hx.eq_or_lt with rfl | hx_pos
  · have hy0 : y = 0 := le_antisymm hyx hy
    subst hy0
    have hev : (fun q : ℝ => ((0 : ℝ) ^ q + (0 : ℝ) ^ q) ^ (1 / q)) =ᶠ[atTop] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
      have hqne : q ≠ 0 := hq.ne'
      have h1q : 1 / q ≠ 0 := one_div_ne_zero hqne
      rw [Real.zero_rpow hqne, add_zero, Real.zero_rpow h1q]
    exact tendsto_const_nhds.congr' hev.symm
  · have h_upper_tend : Tendsto (fun q : ℝ => (2 : ℝ) ^ (1 / q) * x) atTop (𝓝 x) := by
      have h0 : Tendsto (fun q : ℝ => (1 : ℝ) / q) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h2 : Tendsto (fun q : ℝ => (2 : ℝ) ^ (1 / q)) atTop (𝓝 ((2 : ℝ) ^ (0 : ℝ))) :=
        (Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp h0
      rw [Real.rpow_zero] at h2
      simpa [one_mul] using h2.mul_const x
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper_tend ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
      have h1q : 0 ≤ 1 / q := div_nonneg zero_le_one hq.le
      have h1 : x ^ q ≤ x ^ q + y ^ q :=
        le_add_of_nonneg_right (Real.rpow_nonneg hy q)
      calc x = (x ^ q) ^ (1 / q) := by
            rw [← Real.rpow_mul hx_pos.le, mul_one_div_cancel hq.ne', Real.rpow_one]
        _ ≤ (x ^ q + y ^ q) ^ (1 / q) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hx_pos.le q) h1 h1q
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
      have h1q : 0 ≤ 1 / q := div_nonneg zero_le_one hq.le
      have hy_le : y ^ q ≤ x ^ q := Real.rpow_le_rpow hy hyx hq.le
      have hsum : x ^ q + y ^ q ≤ 2 * x ^ q := by linarith
      calc (x ^ q + y ^ q) ^ (1 / q)
          ≤ (2 * x ^ q) ^ (1 / q) :=
            Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg hx_pos.le q) (Real.rpow_nonneg hy q))
              hsum h1q
        _ = (2 : ℝ) ^ (1 / q) * (x ^ q) ^ (1 / q) :=
            Real.mul_rpow (by norm_num) (Real.rpow_nonneg hx_pos.le q)
        _ = (2 : ℝ) ^ (1 / q) * x := by
            rw [← Real.rpow_mul hx_pos.le, mul_one_div_cancel hq.ne', Real.rpow_one]

theorem OMA.solution : type_of% @OMA.S_mo_499743.main := by
  constructor
  · intro x y hx hy
    rcases le_total y x with hyx | hxy
    · rw [max_eq_left hyx]
      exact tendsto_lp_norm_le hy hyx
    · rw [max_eq_right hxy]
      have hcomm : (fun q : ℝ => (x ^ q + y ^ q) ^ (1 / q)) =
          fun q : ℝ => (y ^ q + x ^ q) ^ (1 / q) := by
        funext q; rw [add_comm]
      rw [hcomm]
      exact tendsto_lp_norm_le hx hxy
  · rintro ⟨op, hcomm, hassoc, hdist, hmax⟩
    have h11 : op 1 1 = 1 := by
      have h := hmax 1 1 zero_le_one zero_le_one
      simpa using h
    have h10 : op 1 0 = 1 := by
      have h := hmax 1 0 zero_le_one le_rfl
      simpa using h
    have h1neg1 : op 1 (-1) = 0 := by
      have hneg : (-1 : ℂ) * op 1 (-1) = op 1 (-1) := by
        rw [hdist (-1) 1 (-1), mul_one, mul_neg_one, neg_neg, hcomm]
      have h2 : (2 : ℂ) * op 1 (-1) = 0 := by
        calc (2 : ℂ) * op 1 (-1) = op 1 (-1) - (-1 : ℂ) * op 1 (-1) := by ring
          _ = op 1 (-1) - op 1 (-1) := by rw [hneg]
          _ = 0 := sub_self _
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hcontra : (0 : ℂ) = 1 := by
      calc (0 : ℂ) = op 1 (-1) := h1neg1.symm
        _ = op (op 1 1) (-1) := by rw [h11]
        _ = op 1 (op 1 (-1)) := hassoc 1 1 (-1)
        _ = op 1 0 := by rw [h1neg1]
        _ = 1 := h10
    exact zero_ne_one hcontra
