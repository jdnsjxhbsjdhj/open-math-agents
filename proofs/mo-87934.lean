import OMAStatements.S_mo_87934

/-!
Source: https://mathoverflow.net/questions/87934
Credit: @Kay0k1

On a fixed tangent space, relative pullback metric error at most e < 1 gives two-sided length bounds and convergence of the distortion factor to one via an explicit error bound for e ≤ 1/2. No geometric construction or control of rotations.
-/

open OMA.S_mo_87934

theorem OMA.solution : type_of% @OMA.S_mo_87934.main := by
  intro e x y he hb hx hy h
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have lower : (1-e)*x ≤ y := by
    by_contra! hlt
    have hs := mul_pos (sub_pos.mpr hlt) (show 0 < (1-e)*x+y by linarith)
    nlinarith [mul_nonneg (show 0 ≤ e*(1-e) by nlinarith) (sq_nonneg x)]
  refine ⟨lower, ?_, ?_⟩
  · by_contra! hlt
    have hs := mul_pos (sub_pos.mpr hlt) (show 0 < y+(1+e)*x by
      nlinarith [mul_nonneg he hx])
    nlinarith [mul_nonneg he (sq_nonneg x), sq_nonneg (e*x)]
  · nlinarith [mul_le_mul_of_nonneg_left lower he,
      mul_nonneg (show 0 ≤ e*(1-2*e) by nlinarith) hx]
