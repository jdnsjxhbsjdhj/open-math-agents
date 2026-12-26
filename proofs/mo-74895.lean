import OMAStatements.S_mo_74895

private theorem norm_lt_of_normSq_lt {x y : ℂ}
    (h : Complex.normSq x < Complex.normSq y) : ‖x‖ < ‖y‖ := by
  rw [← Complex.sq_norm, ← Complex.sq_norm] at h
  by_contra! hle
  exact (not_lt_of_ge (pow_le_pow_left₀ (norm_nonneg y) hle 2)) h

private theorem norm_div_lt_one_of_norm_lt {x y : ℂ} (h : ‖x‖ < ‖y‖) :
    y ≠ 0 ∧ ‖x / y‖ < 1 := by
  have hy : 0 < ‖y‖ := (norm_nonneg x).trans_lt h
  refine ⟨norm_pos_iff.mp hy, ?_⟩
  rw [norm_div, div_lt_iff₀ hy, one_mul]
  exact h

private theorem one_sub_normSq_pos {x : ℂ} (h : ‖x‖ < 1) :
    0 < 1 - Complex.normSq x := by
  rw [← Complex.sq_norm]
  have hs := pow_lt_pow_left₀ h (norm_nonneg x) (by decide : (2 : ℕ) ≠ 0)
  simpa using sub_pos.mpr hs

theorem OMA.solution : type_of% @OMA.S_mo_74895.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have h := norm_lt_of_normSq_lt (sub_pos.mp hab)
    obtain ⟨ha, hdiv⟩ := norm_div_lt_one_of_norm_lt h
    refine ⟨ha, hdiv, ?_⟩
    intro z
    have hz : ‖star z‖ = ‖z‖ := by
      simpa [Complex.star_def] using Complex.norm_conj z
    have hlo := norm_sub_le (a * z + b * star z) (b * star z)
    rw [add_sub_cancel_right, norm_mul, norm_mul, hz] at hlo
    have hhi := norm_add_le (a * z) (b * star z)
    rw [norm_mul, norm_mul, hz] at hhi
    exact ⟨by rw [sub_mul]; linarith, by rwa [add_mul]⟩
  · intro a b hab
    dsimp
    obtain ⟨ha, hdiv⟩ := norm_div_lt_one_of_norm_lt
      (norm_lt_of_normSq_lt (sub_pos.mp hab))
    have hden : 0 < 1 - ‖b / a‖ := sub_pos.mpr hdiv
    have hn := norm_nonneg (b / a)
    constructor
    · rw [le_div_iff₀ hden]
      linarith
    · rw [div_eq_iff hden.ne']
      constructor
      · intro heq
        have hn0 : ‖b / a‖ = 0 := by linarith
        exact (div_eq_zero_iff.mp (norm_eq_zero.mp hn0)).resolve_right ha
      · rintro rfl
        simp
  · intro c a b hc ha
    field_simp
  · intro x y hx hy
    have hid : Complex.normSq (1 + star x * y) - Complex.normSq (x + y) =
        (1 - Complex.normSq x) * (1 - Complex.normSq y) := by
      simp [Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im]
      ring
    have hp := mul_pos (one_sub_normSq_pos hx) (one_sub_normSq_pos hy)
    rw [← hid] at hp
    have h := norm_div_lt_one_of_norm_lt (norm_lt_of_normSq_lt (sub_pos.mp hp))
    exact ⟨hid, h⟩
  · intro x hx
    simpa using one_sub_normSq_pos hx
