import OMAStatements.S_mo_249950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_249950.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ Lam hμ hLam
    exact integral_inv_of_pos hμ (hμ.trans hLam)
  · intro Lam hLam
    have hEq : (fun μ : ℝ => ∫ t in μ..Lam, t⁻¹) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun μ : ℝ => Real.log Lam + -Real.log μ) := by
      filter_upwards [self_mem_nhdsWithin] with μ hμ
      rw [integral_inv_of_pos hμ hLam, Real.log_div hLam.ne' hμ.ne', sub_eq_add_neg]
    refine Filter.Tendsto.congr' hEq.symm ?_
    exact Filter.tendsto_atTop_add_const_left _ (Real.log Lam)
      (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  · intro μ hμ
    have hEq : (fun Lam : ℝ => ∫ t in μ..Lam, t⁻¹) =ᶠ[Filter.atTop]
        (fun Lam : ℝ => Real.log Lam + -Real.log μ) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with Lam hLam
      rw [integral_inv_of_pos hμ hLam, Real.log_div hLam.ne' hμ.ne', sub_eq_add_neg]
    refine Filter.Tendsto.congr' hEq.symm ?_
    exact Filter.tendsto_atTop_add_const_right _ (-Real.log μ) Real.tendsto_log_atTop
  · intro k L
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · dsimp only
    constructor
    · intro h
      have h01 := congr_fun (congr_fun h 0) 1
      simp [Real.pi_ne_zero, Complex.I_ne_zero] at h01
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro Lam hLam
    have hEq : (fun μ : ℝ => (∫ t in μ..Lam, t⁻¹) - ∫ t in μ..Lam, (t⁻¹ - (1 + t)⁻¹))
        =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun μ : ℝ => Real.log ((1 + Lam) / (1 + μ))) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds hLam)] with μ hμ hμL
      have hμpos : 0 < μ := hμ
      have hint1 : IntervalIntegrable (fun t : ℝ => t⁻¹) MeasureTheory.volume μ Lam := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hμL.le]
        intro t ht
        exact continuousAt_inv₀ (lt_of_lt_of_le hμ ht.1).ne' |>.continuousWithinAt
      have hint2 : IntervalIntegrable (fun t : ℝ => (1 + t)⁻¹) MeasureTheory.volume μ Lam := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hμL.le]
        intro t ht
        have htpos : 0 < 1 + t := by linarith [hμpos, ht.1]
        exact (continuousAt_const.add continuousAt_id).inv₀ htpos.ne' |>.continuousWithinAt
      rw [← intervalIntegral.integral_sub hint1 (hint1.sub hint2)]
      simp only [sub_sub_cancel]
      rw [intervalIntegral.integral_comp_add_left (fun t : ℝ => t⁻¹) 1]
      exact integral_inv_of_pos (by linarith [hμpos]) (by linarith [hLam])
    refine Filter.Tendsto.congr' hEq.symm ?_
    have hcont : ContinuousAt (fun μ : ℝ => Real.log ((1 + Lam) / (1 + μ))) 0 := by
      refine Real.continuousAt_log ?_ |>.comp ?_
      · simp [ne_of_gt (by linarith : 0 < 1 + Lam)]
      · exact continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
