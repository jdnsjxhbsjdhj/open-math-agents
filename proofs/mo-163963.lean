import OMAStatements.S_mo_163963

open MeasureTheory
open OMA.S_mo_163963

theorem OMA.solution : type_of% @OMA.S_mo_163963.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨M, ρ, hM, hρ, h⟩
    let ε : ℝ := 1 / (4 * (M + 1))
    have hε : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨_, heq⟩ := h ε hε
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -ε) (b := ε) (f := ρ) (C := M) (fun x _ => by simpa only [Real.norm_eq_abs] using hρ x)
    rw [heq, norm_one, abs_of_nonneg (by linarith : 0 ≤ ε - -ε)] at hb
    have hprod : ε * (4 * (M + 1)) = 1 := by
      dsimp [ε]
      field_simp
    nlinarith
  · intro f a b x hf
    have hshift (y : ℝ) :
        (∫ p in a..b, f (y + p)) = ∫ u in (y + a)..(y + b), f u := by
      simpa [add_comm] using intervalIntegral.integral_comp_add_right f y (a := a) (b := b)
    refine ⟨hshift x, ?_⟩
    simp_rw [hshift]
    let F : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, f u
    have hF (t : ℝ) : HasDerivAt F (f t) t :=
      intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
        hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    have hrepr (y : ℝ) :
        (∫ u in (y + a)..(y + b), f u) = F (y + b) - F (y + a) := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hf.intervalIntegrable 0 (y + a)) (hf.intervalIntegrable (y + a) (y + b))
      dsimp [F]
      linarith
    simp_rw [hrepr]
    have htranslate (c : ℝ) : HasDerivAt (fun y : ℝ => F (y + c)) (f (x + c)) x := by
      simpa [Function.comp_def] using (hF (x + c)).comp x ((hasDerivAt_id x).add_const c)
    exact (htranslate b).sub (htranslate a)
  · intro X T a b c α β hab hα hβ hadd hmul
    refine ⟨?_, ?_, fun hpos => intervalIntegral.integral_nonneg hab (fun p _ => hpos p)⟩
    · simp_rw [hadd]
      exact intervalIntegral.integral_add (hα.intervalIntegrable _ _) (hβ.intervalIntegrable _ _)
    · simp_rw [hmul]
      exact intervalIntegral.integral_const_mul c _
  · intro f a b x hf hx
    simpa [mul_comm] using
      intervalIntegral.integral_comp_mul_right f (a := a) (b := b) (c := x) hx.ne'
