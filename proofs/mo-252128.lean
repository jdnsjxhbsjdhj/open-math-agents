import OMAStatements.S_mo_252128
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

-- Problem: Decay, boundedness, and expectation of the GBM time change (MathOverflow 252128)
-- Credit: @yhay81

open Filter Real intervalIntegral in
theorem OMA.solution : type_of% @OMA.S_mo_252128.main := by
  intro v₀ α ρ B hα _ _ _ hl v _
  have h2 : 0 < α ^ 2 := by positivity
  have hv : Continuous fun s => v s ^ 2 := by fun_prop
  -- eventually the exponent of `v` is at most `-(α²/4) t`, by the strong law `B t / t → 0`
  have hT : ∀ᶠ t in atTop, -α ^ 2 * t / 2 + α * B t ≤ t * -(α ^ 2 / 4) := by
    filter_upwards [(hl.const_mul α).eventually_lt_const (by linarith : α * 0 < α ^ 2 / 4),
      eventually_gt_atTop 0] with t h ht
    rw [← mul_div_assoc, div_lt_iff₀ ht] at h
    linarith
  obtain ⟨T, hT'⟩ := eventually_atTop.1 hT
  refine ⟨mul_zero v₀ ▸ (tendsto_exp_atBot.comp (tendsto_atBot_mono' _ hT
    (tendsto_id.atTop_mul_const_of_neg (by linarith)))).const_mul v₀,
    ⟨(1 - ρ ^ 2) * ((∫ s in 0..T, v s ^ 2) + 2 * v₀ ^ 2 / α ^ 2 * exp (T * -(α ^ 2 / 2))),
      fun t _ => mul_le_mul_of_nonneg_left ?_ (by nlinarith)⟩, fun t => ?_⟩
  · -- split at `T`; past `T`, compare `v²` with the derivative of `-(2v₀²/α²) e^{-α² s/2}`
    rw [← integral_add_adjacent_intervals (hv.intervalIntegrable 0 T) (hv.intervalIntegrable T t)]
    gcongr
    obtain h | h := le_total T t
    · refine (integral_le_sub_of_hasDeriv_right_of_le h (by fun_prop) (fun x _ =>
        ((hasDerivAt_mul_const (-(α ^ 2 / 2))).exp.const_mul (2 * v₀ ^ 2 / α ^ 2)).neg.hasDerivWithinAt)
        hv.integrableOn_Icc fun x hx => ?_).trans (by simp; positivity)
      refine le_of_le_of_eq (b := v₀ ^ 2 * exp (x * -(α ^ 2 / 2))) ?_ (by field_simp)
      norm_num [v, mul_pow, ← exp_nat_mul]
      gcongr
      linarith [hT' x hx.1.le]
    · rw [integral_symm]
      exact (neg_nonpos.2 (integral_nonneg h fun s _ => sq_nonneg (v s))).trans (by positivity)
  · -- FTC with the antiderivative `v₀²/α² e^{α² s}`
    rw [integral_eq_sub_of_hasDerivAt (fun s _ => ((hasDerivAt_const_mul (α ^ 2)).exp.const_mul
      (v₀ ^ 2 / α ^ 2)).congr_deriv (by rw [mul_assoc, ← exp_add]; field_simp; ring_nf))
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
    ring
