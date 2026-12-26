import OMAStatements.S_mo_393668

open OMA.S_mo_393668

theorem OMA.solution : type_of% @OMA.S_mo_393668.main := by
  intro c t r θ G L hr hfe hconj hG
  let s : ℂ := c + t * Complex.I
  let w := G s * L s
  have hs : starRingEnd ℂ s = 2 * (c : ℂ) - s := by
    apply Complex.ext <;> simp [s, Complex.mul_re, Complex.mul_im] <;> ring
  have hw : starRingEnd ℂ w = w := by
    exact (hconj s).trans (by rw [hs, hfe s])
  have hi : w.im = 0 := by
    have he := congrArg Complex.im hw
    change -w.im = w.im at he
    linarith
  have hgRe : (G s).re = r * Real.cos θ := by
    change (G (c + t * Complex.I)).re = _
    rw [hG]
    simp [Complex.mul_re, Complex.exp_re, Complex.mul_im]
  have hgIm : (G s).im = r * Real.sin θ := by
    change (G (c + t * Complex.I)).im = _
    rw [hG]
    simp [Complex.mul_im, Complex.exp_im, Complex.mul_re]
  have hre : w.re = (r * Real.cos θ) * (L s).re - (r * Real.sin θ) * (L s).im := by
    simp only [w, Complex.mul_re, hgRe, hgIm]
  have him : w.im = (r * Real.cos θ) * (L s).im + (r * Real.sin θ) * (L s).re := by
    simp only [w, Complex.mul_im, hgRe, hgIm]
  have hphase : (L s).im = -(w.re / r) * Real.sin θ := by
    have he : r * (L s).im = -(w.re * Real.sin θ) := by
      calc
        r * (L s).im = r * (L s).im * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
          rw [Real.sin_sq_add_cos_sq, mul_one]
        _ = w.im * Real.cos θ - w.re * Real.sin θ := by rw [hre, him]; ring
        _ = -(w.re * Real.sin θ) := by rw [hi]; ring
    apply (mul_right_inj' hr.ne').mp
    rw [he]
    field_simp
    <;> ring
  change w.im = 0 ∧ (L s).im = -(w.re / r) * Real.sin θ ∧
    |(L s).im| ≤ |w.re / r| ∧
    ((L s).im = 0 ↔ w.re / r = 0 ∨ Real.sin θ = 0)
  refine ⟨hi, hphase, ?_, ?_⟩
  · rw [hphase, abs_mul, abs_neg]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_sin θ, Real.sin_le_one θ⟩)
  · rw [hphase, mul_eq_zero, neg_eq_zero]
