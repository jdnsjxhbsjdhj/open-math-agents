import OMAStatements.S_mo_362117

open OMA.S_mo_362117 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_362117.main := by
  have hd (w : ℂ) : deriv cover w = 2*w := by
    unfold cover
    simp
  have hb (z : ℂ) : branch z ↔ z = 0 := by
    constructor
    · rintro ⟨w,rfl,h⟩
      rw [hd] at h
      have hw := (mul_eq_zero.mp h).resolve_left two_ne_zero
      simp [cover, hw]
    · rintro rfl
      exact ⟨0, by simp [cover], by simp [hd]⟩
  refine ⟨fun _ _ => sq_eq_sq_iff_eq_or_eq_neg, hb, ?_, ?_⟩
  · intro r hr
    refine ⟨?_,?_,?_,?_⟩
    · intro w hw
      unfold gen
      field_simp
    · intro w
      unfold gen constantTerm cover
      ring
    · intro A B h
      have hB : B = 0 := by
        apply Polynomial.funext
        intro z
        obtain ⟨w,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
        have h1 := h w
        have h2 := h (-w)
        simp only [gen, cover, neg_sq] at h1 h2
        rw [eval_zero]
        linear_combination (h1 + h2) / 2
      have hA : A * r * X = 0 := by
        apply Polynomial.funext
        intro z
        obtain ⟨w,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
        have h1 := h w
        simp only [gen, cover, hB, eval_zero, add_zero] at h1
        simp only [eval_mul, eval_X, eval_zero]
        linear_combination w * h1
      exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp hA).resolve_right X_ne_zero)).resolve_right hr, hB⟩
    · intro z
      simp [disc, constantTerm, hb, mul_eq_zero]
  · refine ⟨?_, by simp [disc,constantTerm], by simp [hb]⟩
    intro h
    have h0 := congrArg (eval (0 : ℂ)) h
    simp at h0
