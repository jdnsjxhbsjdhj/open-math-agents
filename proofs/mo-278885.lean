import OMAStatements.S_mo_278885

open MeasureTheory Filter Topology Complex

theorem OMA.solution : type_of% @OMA.S_mo_278885.main := by
  intro g hg ⟨s, hs⟩
  let f : ℝ → ℂ := fun t => cexp (I * (s : ℂ) * (t : ℂ))
  let h : ℝ → ℂ := fun t => ((Real.exp (-(t ^ 2)) : ℝ) : ℂ) * cexp (I * (s : ℂ) * (t : ℂ))
  refine ⟨f, h, 0, ?_, ⟨1, ?_⟩, ?_, ?_, ?_⟩
  · -- Continuous f
    exact Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal))
  · -- Bounded f
    intro t
    simp only [f, Complex.norm_exp]
    have : (I * (s : ℂ) * (t : ℂ)).re = 0 := by
      have : I * (s : ℂ) * (t : ℂ) = ((s * t : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    rw [this, Real.exp_zero]
  · -- Integrable h
    have hgauss : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) volume :=
      by simpa using integrable_exp_neg_mul_sq (b := 1) (by norm_num)
    refine hgauss.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        ((continuous_id'.pow 2).neg))).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    · simp only [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_exp]
      have : (I * (s : ℂ) * (t : ℂ)).re = 0 := by
        have : I * (s : ℂ) * (t : ℂ) = ((s * t : ℝ) : ℂ) * I := by push_cast; ring
        rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
      rw [this, Real.exp_zero, mul_one]
  · -- g * f ≡ 0 → 0
    have hzero : ∀ x : ℝ, ∫ t : ℝ, g (x - t) * f t = 0 := by
      intro x
      have hsub := MeasureTheory.integral_sub_left_eq_self (fun u : ℝ => g u * f (x - u)) volume x
      have h1 : (∫ t : ℝ, g (x - t) * f t) = ∫ u : ℝ, g u * f (x - u) := by
        simpa [sub_sub_cancel] using hsub
      rw [h1]
      have hfac : ∀ u : ℝ, g u * f (x - u) = cexp (I * (s : ℂ) * (x : ℂ)) * (cexp (-(I * (s : ℂ) * (u : ℂ))) * g u) := by
        intro u
        simp only [f]
        have : I * (s : ℂ) * ((x - u : ℝ) : ℂ) = I * (s : ℂ) * (x : ℂ) + -(I * (s : ℂ) * (u : ℂ)) := by
          push_cast; ring
        rw [this, Complex.exp_add]
        ring
      simp_rw [hfac, MeasureTheory.integral_const_mul, hs, mul_zero]
    simp_rw [hzero, zero_mul]
    exact tendsto_const_nhds
  · -- h * f (x) = √π * exp (i s x) does not tend to 0
    rw [zero_mul]
    have hh_conv : ∀ x : ℝ, ∫ t : ℝ, h (x - t) * f t =
        ((Real.sqrt Real.pi : ℝ) : ℂ) * cexp (I * (s : ℂ) * (x : ℂ)) := by
      intro x
      have hsub := MeasureTheory.integral_sub_left_eq_self (fun u : ℝ => h u * f (x - u)) volume x
      have h1 : (∫ t : ℝ, h (x - t) * f t) = ∫ u : ℝ, h u * f (x - u) := by
        simpa [sub_sub_cancel] using hsub
      rw [h1]
      have hfac : ∀ u : ℝ, h u * f (x - u) =
          cexp (I * (s : ℂ) * (x : ℂ)) * ((Real.exp (-(u ^ 2)) : ℝ) : ℂ) := by
        intro u
        simp only [h, f]
        have : I * (s : ℂ) * (u : ℂ) + I * (s : ℂ) * ((x - u : ℝ) : ℂ) =
            I * (s : ℂ) * (x : ℂ) := by push_cast; ring
        calc ((Real.exp (-(u ^ 2)) : ℝ) : ℂ) * cexp (I * (s : ℂ) * (u : ℂ)) * cexp (I * (s : ℂ) * ((x - u : ℝ) : ℂ))
            = ((Real.exp (-(u ^ 2)) : ℝ) : ℂ) * (cexp (I * (s : ℂ) * (u : ℂ)) * cexp (I * (s : ℂ) * ((x - u : ℝ) : ℂ))) := by ring
          _ = ((Real.exp (-(u ^ 2)) : ℝ) : ℂ) * cexp (I * (s : ℂ) * (x : ℂ)) := by rw [← Complex.exp_add, this]
          _ = cexp (I * (s : ℂ) * (x : ℂ)) * ((Real.exp (-(u ^ 2)) : ℝ) : ℂ) := by ring
      simp_rw [hfac]
      rw [MeasureTheory.integral_const_mul]
      have hre_int : ∫ a : ℝ, ((Real.exp (-(a ^ 2)) : ℝ) : ℂ) =
          ((∫ a : ℝ, Real.exp (-(a ^ 2)) : ℝ) : ℂ) := integral_ofReal
      rw [hre_int]
      have hg1 : ∫ u : ℝ, Real.exp (-(u ^ 2)) = Real.sqrt Real.pi := by
        simpa using integral_gaussian (1 : ℝ)
      rw [hg1, mul_comm]
    intro htend
    have hnorm := htend.norm
    simp_rw [hh_conv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_exp] at hnorm
    have hre : ∀ x : ℝ, (I * (s : ℂ) * (x : ℂ)).re = 0 := fun x => by
      have : I * (s : ℂ) * (x : ℂ) = ((s * x : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    simp_rw [hre, Real.exp_zero, mul_one, norm_zero] at hnorm
    have hsq0 : Real.sqrt Real.pi = 0 := tendsto_nhds_unique tendsto_const_nhds hnorm
    exact (Real.sqrt_pos.mpr Real.pi_pos).ne' hsq0
