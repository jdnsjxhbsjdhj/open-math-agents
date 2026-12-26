import FormalConjectures.GreensOpenProblems.«35»

/-! The convolution has unit L¹ mass, so the integrated pointwise bound simplifies directly. -/

open MeasureTheory Convolution

theorem OMA.solution : type_of% @Green35.variants.c_inf_lower_young := by
  apply le_sInf
  rintro _ ⟨f, v, rfl⟩
  have ⟨i, p, _, u⟩ := v
  let g := f ⋆ f
  have t := i.integrable_convolution (.lsmul ℝ ℝ) i
  have z x : 0 ≤ g x := integral_nonneg fun _ ↦ mul_nonneg (p _) (p _)
  have m : (∫⁻ x, ‖g x‖ₑ) = 1 := by
    simp_rw [Real.enorm_eq_ofReal (z _)]
    rw [← ofReal_integral_eq_lintegral_ofReal t (.of_forall z)]
    simp [integral_convolution (.lsmul ℝ ℝ) i i, u]
  refine le_trans (b := eLpNorm g 2 ^ 2) ?_ ?_
  · gcongr; exact sInf_le ⟨f,v,rfl⟩
  erw [← ENNReal.rpow_two, eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by simp)]
  conv_rhs =>
    rw [← mul_one (eLpNorm g ⊤ volume), ← m, ← lintegral_const_mul'' _ t.aemeasurable.enorm]
  exact lintegral_mono_ae ((ae_le_eLpNormEssSup (f := g)).mono fun _ h ↦ by
    erw [ENNReal.rpow_two, sq, eLpNorm_exponent_top]
    gcongr)
