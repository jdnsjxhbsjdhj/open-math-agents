import OMAStatements.S_mo_244932

section
open OMA.S_mo_244932 Filter Set Real intervalIntegral

private theorem L {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    x * deriv (fun t => log (cuspG t)) x = -2 - 2 / log x := by
  have := (log_neg h0 h1).ne
  simp only [cuspG, one_div, log_inv]
  rw [((((hasDerivAt_pow 2 x).const_mul 2).fun_mul ((hasDerivAt_log h0.ne').fun_pow 2)).log
    (by positivity)).fun_neg.deriv]
  norm_num
  field

private theorem P {e x : ℝ} (he : 0 < e) (hh : e < 1 / 2) (hx : x ∈ uIcc e (1 / 2)) :
    HasDerivAt (fun r => (-2 * log r)⁻¹) (cuspG x * x) x ∧
    HasDerivAt (fun r => -log (-log r) / √2) √(cuspG x) x ∧ ContinuousAt (fun r => cuspG r) x := by
  rw [uIcc_of_le hh.le] at hx
  have h0 := he.trans_le hx.1
  have h1 := log_neg h0 (hx.2.trans_lt (by norm_num))
  have := h1.ne
  unfold cuspG
  refine ⟨(((hasDerivAt_log h0.ne').const_mul (-2)).fun_inv (by positivity)).congr_deriv
    (by field), (((hasDerivAt_log h0.ne').fun_neg.log (neg_ne_zero.2 this)).fun_neg.div_const
      √2).congr_deriv ?_, by fun_prop (disch := positivity)⟩
  simp only [one_div, sqrt_inv, sqrt_mul' _ (sq_nonneg _), sqrt_sq_eq_abs, abs_of_pos h0,
    abs_of_neg h1]
  field

theorem OMA.solution : type_of% @OMA.S_mo_244932.main := by
  have hn := tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  have hb : ∀ᶠ x : ℝ in nhdsWithin 0 (Ioi 0), x ∈ Ioo 0 (1 / 2 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  refine ⟨fun r hp hr => ?_, (and_iff_left_of_imp fun A => ?_).2 fun e he hh => ?_,
    (and_iff_left_of_imp fun B => ?_).2 fun e he hh => ?_, ?_⟩
  · have := (log_neg hp hr).ne
    rw [EventuallyEq.deriv_eq (eventually_of_mem (Ioo_mem_nhds hp hr) fun t ht => L ht.1 ht.2),
      (((hasDerivAt_const r (2 : ℝ)).fun_div (hasDerivAt_log hp.ne') this).const_sub (-2)).deriv]
    unfold cuspG
    exact ⟨by positivity, by field⟩
  · simpa using (tendsto_const_nhds.sub ((hn.const_mul_atTop two_pos).const_div_atTop 1)).congr'
      (hb.mono fun x hx => (A x hx.1 hx.2).symm)
  · rw [integral_eq_sub_of_hasDerivAt (fun x hx => (P he hh hx).1)
      (ContinuousOn.intervalIntegrable fun x hx =>
        ((P he hh hx).2.2.mul continuousAt_id).continuousWithinAt)]
    simp
  · exact (((tendsto_log_atTop.comp hn).atTop_add tendsto_const_nhds).atTop_div_const
      (by positivity)).congr' (hb.mono fun x hx => (B x hx.1 hx.2).symm)
  · rw [integral_eq_sub_of_hasDerivAt (fun x hx => (P he hh hx).2.1)
      (ContinuousOn.intervalIntegrable fun x hx => (P he hh hx).2.2.sqrt.continuousWithinAt),
      one_div 2, log_inv, neg_neg]
    ring
  · simpa [cuspG, mul_pow, mul_assoc] using
      ((continuous_mul_log.tendsto 0).pow 2 |>.const_mul 2).mono_left nhdsWithin_le_nhds

end
