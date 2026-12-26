import OMAStatements.S_mo_260725

open OMA.S_mo_260725

theorem OMA.solution : type_of% @OMA.S_mo_260725.main := by
  have integrateConstant (f : ℝ → ℝ) :
      (∫ θ in (0 : ℝ)..Real.pi, (∫ _φ in (0 : ℝ)..(2 * Real.pi), f θ)) =
        2 * Real.pi * (∫ θ in (0 : ℝ)..Real.pi, f θ) := by
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul]
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro t ht
    rw [integrateConstant]
    congr 1
    have h (x : ℝ) :
        HasDerivAt (fun y : ℝ => Real.exp (-t * Real.cos y) / t)
          (Real.exp (-t * Real.cos x) * Real.sin x) x := by
      convert (((Real.hasDerivAt_cos x).const_mul (-t)).exp.div_const t) using 1
      all_goals first | rfl | (field_simp [ht] <;> ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)]
    · simp only [Real.cos_pi, Real.cos_zero, mul_one, mul_neg_one, neg_neg]
      rw [div_neg]
      ring
    · exact (by fun_prop : Continuous (fun x : ℝ =>
        Real.exp (-t * Real.cos x) * Real.sin x)).intervalIntegrable _ _
  · have h : HasDerivAt (fun t : ℝ => Real.exp t - Real.exp (-t)) 2 0 := by
      convert (Real.hasDerivAt_exp (0 : ℝ)).sub
        ((Real.hasDerivAt_exp (-(0 : ℝ))).comp 0 ((hasDerivAt_id (0 : ℝ)).neg)) using 1
      all_goals first | rfl | norm_num
    have hlim := h.tendsto_slope
    have hscaled := tendsto_const_nhds.mul hlim (a := 2 * Real.pi)
    convert hscaled using 1
    · funext t
      simp only [slope_def_field, sub_zero, neg_zero, Real.exp_zero, sub_self,
        div_neg]
      rw [sub_div, sub_eq_add_neg]
    · ring_nf
  · rw [integrateConstant, integral_sin, Real.cos_pi, Real.cos_zero]
    ring
  · intro a b hab
    have hba : b ≠ a := hab.symm
    constructor <;> field_simp [sub_ne_zero.mpr hab, sub_ne_zero.mpr hba] <;> ring
  · intro a b c hab hbc hac
    dsimp
    have hba := hab.symm
    have hca := hac.symm
    have hcb := hbc.symm
    refine ⟨?_, ?_, ?_⟩ <;>
      field_simp [sub_ne_zero.mpr hab, sub_ne_zero.mpr hbc, sub_ne_zero.mpr hac,
        sub_ne_zero.mpr hba, sub_ne_zero.mpr hca, sub_ne_zero.mpr hcb] <;> ring
