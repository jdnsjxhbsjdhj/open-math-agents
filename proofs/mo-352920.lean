import OMAStatements.S_mo_352920

/-!
# Calibration of the flat slice among free boundary graphs

Source: https://mathoverflow.net/questions/352920
Credit: @Kay0k1

Model case of the question whether a relative homology class of a manifold with boundary
contains an area minimizing free boundary hypersurface. In the strip [0,1] x R the class of
a horizontal slice is represented by graphs of C^1 functions u on [0,1] whose endpoints are
free to slide along the two boundary lines. Main states the calibration inequality: every
such graph has length at least 1, the length of the flat slice, and equality forces u to be
constant on [0,1], so the minimizers are exactly the slices, which meet the boundary
orthogonally. Scope and caveat: one dimensional graphical competitors in a flat strip only;
existence and regularity of minimizers for general compact manifolds with boundary, which
is what the question asks, is a geometric measure theory statement that is not formalized.
-/

open OMA.S_mo_352920

theorem OMA.solution : type_of% @OMA.S_mo_352920.main := by
  intro u hu
  have hc : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have hdiff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hf : Continuous (fun x => Real.sqrt (1 + (deriv u x) ^ 2)) :=
    (continuous_const.add (hc.pow 2)).sqrt
  have hge : ∀ x, 1 ≤ Real.sqrt (1 + (deriv u x) ^ 2) := by
    intro x
    rw [Real.one_le_sqrt]
    nlinarith [sq_nonneg (deriv u x)]
  have h1 : ∫ _x in (0:ℝ)..1, (1:ℝ) = 1 := by simp
  constructor
  · calc (1:ℝ) = ∫ _x in (0:ℝ)..1, (1:ℝ) := h1.symm
      _ ≤ _ := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
          (hf.intervalIntegrable _ _) (fun x _ => hge x)
  · intro heq
    have hz : ∫ x in (0:ℝ)..1, (Real.sqrt (1 + (deriv u x) ^ 2) - 1) = 0 := by
      rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
        heq, h1, sub_self]
    have hg : Continuous (fun x => Real.sqrt (1 + (deriv u x) ^ 2) - 1) :=
      hf.sub continuous_const
    have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
      (Filter.Eventually.of_forall (fun x => sub_nonneg.2 (hge x)))
      (hg.intervalIntegrable _ _)).1 hz
    have hEq : Set.EqOn (fun x => Real.sqrt (1 + (deriv u x) ^ 2) - 1) 0 (Set.Icc 0 1) := by
      refine MeasureTheory.Measure.eqOn_Icc_of_ae_eq (μ := MeasureTheory.volume)
        zero_ne_one ?_ hg.continuousOn continuous_zero.continuousOn
      rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc]
      exact hae
    have hd0 : ∀ t ∈ Set.Icc (0:ℝ) 1, deriv u t = 0 := by
      intro t ht
      have h0 := hEq ht
      simp only [Pi.zero_apply] at h0
      have h2 : Real.sqrt (1 + (deriv u t) ^ 2) = 1 := by linarith
      have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 1 + (deriv u t) ^ 2 by positivity)
      rw [h2] at h3
      have h4 : (deriv u t) ^ 2 = 0 := by linarith
      exact (pow_eq_zero_iff two_ne_zero).1 h4
    intro x hx
    have hI : ∫ t in (0:ℝ)..x, deriv u t = u x - u 0 :=
      intervalIntegral.integral_deriv_eq_sub (fun t _ => hdiff.differentiableAt)
        (hc.intervalIntegrable _ _)
    have hI0 : ∫ t in (0:ℝ)..x, deriv u t = ∫ _t in (0:ℝ)..x, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hx.1] at ht
      exact hd0 t ⟨ht.1, ht.2.trans hx.2⟩
    rw [intervalIntegral.integral_zero] at hI0
    linarith
