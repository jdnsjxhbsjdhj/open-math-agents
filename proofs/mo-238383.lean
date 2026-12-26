import OMAStatements.S_mo_238383

open OMA.S_mo_238383

private theorem tanh_derivative_238383 (t : ℝ) :
    HasDerivAt Real.tanh ((sech t) ^ 2) t := by
  have hc := ne_of_gt (Real.cosh_pos t)
  have hd := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hc
  have he : (Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) /
      Real.cosh t ^ 2 = (sech t) ^ 2 := by
    unfold sech
    rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq]
    simp [inv_pow, one_div]
  rw [he] at hd
  have ht : Real.tanh = Real.sinh / Real.cosh := funext Real.tanh_eq_sinh_div_cosh
  rw [ht]
  exact hd

private theorem tanh_at_top_238383 :
    Filter.Tendsto Real.tanh Filter.atTop (nhds 1) := by
  have hx : Filter.Tendsto (fun t : ℝ => Real.exp (-t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
  have hq := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hx.pow 2)).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add (hx.pow 2)) (by norm_num)
  simp only [zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero, div_one] at hq
  convert hq using 1
  ext t
  rw [Real.tanh_eq]
  change (Real.exp t - Real.exp (-t)) / (Real.exp t + Real.exp (-t)) =
    (1 - Real.exp (-t) ^ 2) / (1 + Real.exp (-t) ^ 2)
  have hp := Real.exp_pos t
  have hn := Real.exp_pos (-t)
  have hm : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [div_eq_div_iff (ne_of_gt (add_pos hp hn)) (by positivity)]
  linear_combination (2 * Real.exp (-t)) * hm

theorem OMA.solution : type_of% @OMA.S_mo_238383.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k1 k2 h
    have hk : k2 = -k1 := by linarith
    subst k2
    exact ⟨by ring, by nlinarith [sq_nonneg k1], by ring,
      add_nonneg (sq_nonneg _) (sq_nonneg _)⟩
  · intro a b u K hab ha hb hd hs hp hk
    have hf : ∀ t ∈ Set.uIcc a b, HasDerivAt
        (fun x => u x * deriv u x)
        ((deriv u t) ^ 2 + u t * deriv (deriv u) t) t := by
      intro t ht
      simpa only [pow_two, Pi.mul_def] using
        ((hd t ht).1.hasDerivAt.mul (hd t ht).2.hasDerivAt)
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hf
      (hs.add hp).intervalIntegrable
    rw [ha, hb, zero_mul, zero_mul, sub_zero] at hi
    rw [intervalIntegral.integral_add hs.intervalIntegrable hp.intervalIntegrable] at hi
    have he : (fun t => u t * (-deriv (deriv u) t + 2 * K t * u t)) =
        (fun t => -(u t * deriv (deriv u) t) + 2 * K t * (u t) ^ 2) := by
      funext t
      ring
    have hneg : ContinuousOn (fun t => -(u t * deriv (deriv u) t)) (Set.uIcc a b) :=
      hp.neg
    rw [he, intervalIntegral.integral_add hneg.intervalIntegrable hk.intervalIntegrable,
      intervalIntegral.integral_neg, intervalIntegral.integral_add hs.intervalIntegrable
        hk.intervalIntegrable]
    linarith
  · intro t
    have hh := Real.cosh_pos t
    have hs : 0 < sech t := inv_pos.mpr hh
    refine ⟨by ring, by ring, neg_lt_zero.mpr (pow_pos hs _), by ring, ?_⟩
    unfold sech
    field_simp
    <;> ring
  · refine ⟨?_, Real.tanh_zero, ?_, tanh_at_top_238383, ?_⟩
    · intro t
      have hder : deriv Real.tanh = fun x => (sech x) ^ 2 :=
        funext fun x => (tanh_derivative_238383 x).deriv
      rw [hder]
      have hc := ne_of_gt (Real.cosh_pos t)
      have hi := ((Real.hasDerivAt_cosh t).inv hc).pow 2
      unfold sech
      change deriv (Real.cosh⁻¹ ^ 2) t + _ = 0
      rw [hi.deriv, Real.tanh_eq_sinh_div_cosh]
      simp only [Pi.inv_apply]
      norm_num only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
      field_simp [hc]
      <;> ring
    · exact Real.abs_tanh_lt_one
    · have hn := tanh_at_top_238383.comp Filter.tendsto_neg_atBot_atTop
      have he : (fun t : ℝ => Real.tanh (-t)) = fun t => -Real.tanh t := by
        funext t
        exact Real.tanh_neg t
      change Filter.Tendsto (fun t : ℝ => Real.tanh (-t)) _ _ at hn
      rw [he] at hn
      simpa only [neg_neg] using hn.neg
