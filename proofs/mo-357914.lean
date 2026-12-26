import OMAStatements.S_mo_357914

open OMA.S_mo_357914
open Filter Set

theorem OMA.solution : type_of% @OMA.S_mo_357914.main := by
  have hs (l : ℝ) (hl : 0 < l) : 0 < Real.sinh (l / 2) :=
    Real.sinh_pos_iff.mpr (by positivity)
  have hhalf : Tendsto (fun l : ℝ => l / 2) atTop atTop := by
    simpa [div_eq_mul_inv] using
      (tendsto_id.atTop_mul_const (by norm_num : 0 < (2 : ℝ)⁻¹))
  have hzero : Tendsto (fun l : ℝ => Real.sinh (l / 2)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hc : Continuous (fun l : ℝ => Real.sinh (l / 2)) := by fun_prop
    have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using ht
  have hright : Tendsto (fun l : ℝ => Real.sinh (l / 2))
      (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hzero, ?_⟩
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with l hl
    exact hs l hl
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro l hl
    have hp := hs l hl
    have hw : Real.sinh (collarW l) = 1 / Real.sinh (l / 2) := Real.sinh_arsinh _
    refine ⟨Real.sinh_pos_iff.mp (hw ▸ (by positivity : 0 < 1 / Real.sinh (l / 2))), ?_, ?_⟩
    · rw [hw]
      field_simp
    · have h₁ := Real.cosh_sq_sub_sinh_sq (collarW l)
      have h₂ := Real.cosh_sq_sub_sinh_sq (l / 2)
      rw [hw] at h₁
      have he : Real.cosh (collarW l) ^ 2 =
          (Real.cosh (l / 2) / Real.sinh (l / 2)) ^ 2 := by
        rw [div_pow, eq_div_iff (pow_ne_zero _ hp.ne')]
        rw [show Real.cosh (collarW l) ^ 2 =
          1 + (1 / Real.sinh (l / 2)) ^ 2 by linarith]
        field_simp
        nlinarith
      have ha := Real.cosh_pos (collarW l)
      have hb : 0 < Real.cosh (l / 2) / Real.sinh (l / 2) := div_pos (Real.cosh_pos _) hp
      nlinarith
  · intro a ha b hb hab
    apply Real.sinhOrderIso.symm.strictMono
    exact one_div_lt_one_div_of_lt (hs a ha) (Real.sinhOrderIso.strictMono (by linarith))
  · have ht : Tendsto (fun l : ℝ => (Real.sinh (l / 2))⁻¹)
        (nhdsWithin 0 (Ioi 0)) atTop := hright.inv_tendsto_nhdsGT_zero
    have ha : Tendsto Real.arsinh atTop atTop := Real.sinhOrderIso.symm.tendsto_atTop
    rw [show collarW = Real.arsinh ∘ (fun l : ℝ => (Real.sinh (l / 2))⁻¹) by
      funext l
      simp only [collarW, one_div, Function.comp_apply]]
    exact ha.comp ht
  · have hc : Tendsto Real.arsinh (nhds 0) (nhds 0) := by
      simpa using (Real.continuous_arsinh.continuousAt (x := (0 : ℝ))).tendsto
    have ht : Tendsto (fun l : ℝ => Real.sinh (l / 2)) atTop atTop :=
      Real.sinhOrderIso.tendsto_atTop.comp hhalf
    have hi : Tendsto (fun l : ℝ => (Real.sinh (l / 2))⁻¹) atTop (nhds 0) :=
      ht.inv_tendsto_atTop
    rw [show collarW = Real.arsinh ∘ (fun l : ℝ => (Real.sinh (l / 2))⁻¹) by
      funext l
      simp only [collarW, one_div, Function.comp_apply]]
    exact hc.comp hi
  · intro r df C hr hlt
    dsimp
    have hp : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr hlt)
    rw [mul_inv_rev, mul_comm ((-Real.log r)⁻¹)]
    refine ⟨inv_pos.mpr hp, rfl, ?_, ?_⟩
    · intro h
      rw [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right h (inv_nonneg.mpr hp.le)
    · intro M h
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hp.le)
  · exact (tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero).inv_tendsto_atTop
