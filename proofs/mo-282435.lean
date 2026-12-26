import OMAStatements.S_mo_282435
open Complex OMA.S_mo_282435

-- Credit: @pankajarm
lemma OMA.S_mo_282435.dbl_periodic_bounded (h : ℂ → ℂ) (hc : Continuous h)
    (h1 : Function.Periodic h 1) (hI : Function.Periodic h I) :
    Bornology.IsBounded (Set.range h) := by
  have hK : IsCompact ((Set.Icc (0 : ℝ) 1) ×ℂ (Set.Icc (0 : ℝ) 1)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  refine ((hK.image hc).isBounded).subset ?_
  rintro _ ⟨w, rfl⟩
  refine ⟨w - (⌊w.re⌋ : ℤ) * 1 - (⌊w.im⌋ : ℤ) * I, ?_, ?_⟩
  · simp [mem_reProdIm]
    exact ⟨(Int.fract_lt_one _).le, (Int.fract_lt_one _).le⟩
  · rw [hI.sub_int_mul_eq, h1.sub_int_mul_eq]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_282435.main) := by
  intro H
  obtain ⟨f, hf, hne, hrel⟩ := H 0 (1/2)
  have hp1 : ∀ w, f (w + 1) = f w := fun w => by simpa [mult] using hrel false w
  have hm : exp (-(2 * (Real.pi : ℂ) * I * (1/2))) = -1 := by
    have : -(2 * (Real.pi : ℂ) * I * (1/2)) = -(Real.pi * I) := by ring
    rw [this, Complex.exp_neg, exp_pi_mul_I]; norm_num
  have hpI : ∀ w, f (w + I) = - f w := by
    intro w; have := hrel true w
    simp only [mult, if_true, mul_zero, neg_zero, exp_zero, mul_one] at this
    rw [this, hm]; ring
  set h : ℂ → ℂ := fun w => f w * f (w + I / 2) with hh
  have hd : Differentiable ℂ h := hf.mul (hf.comp (differentiable_id.add_const _))
  have h1 : Function.Periodic h 1 := by
    intro w; simp only [hh]
    rw [hp1, show w + 1 + I / 2 = (w + I / 2) + 1 by ring, hp1]
  have hI : Function.Periodic h I := by
    intro w; simp only [hh]
    rw [hpI, show w + I + I / 2 = (w + I / 2) + I by ring, hpI]
    ring
  have hb := dbl_periodic_bounded h hd.continuous h1 hI
  have hc := hd.apply_eq_apply_of_bounded hb (I / 2) 0
  have hhalf : h (I / 2) = - h 0 := by
    simp only [hh]
    rw [show I / 2 + I / 2 = 0 + I by ring, hpI]
    simp only [zero_add]; ring
  rw [hhalf] at hc
  have h0 : h 0 = 0 := by linear_combination -hc / 2
  simp only [hh, zero_add] at h0
  rcases mul_eq_zero.mp h0 with h0 | h0
  · exact hne 0 h0
  · exact hne _ h0
