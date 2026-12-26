import OMAStatements.S_mo_204646

/-
Source: https://mathoverflow.net/questions/204646
Credit: @Kay0k1
Exact constant-mode classification for a cubic reaction with arbitrary linear coefficient a. The Bessel multiplier at frequency zero is one for every fractional exponent. Nonzero real constant solutions exist exactly for a below one. No nonconstant modes are treated.
-/

theorem OMA.solution : type_of% @OMA.S_mo_204646.main := by
  intro s a _ _
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero, Real.one_rpow, one_mul]
  constructor
  · rintro ⟨c,hc,h⟩
    have e : c * (1-a-c^2) = 0 := by linear_combination h
    have := (mul_eq_zero.mp e).resolve_left hc
    nlinarith [sq_pos_of_ne_zero hc]
  · intro h
    refine ⟨Real.sqrt (1-a), (Real.sqrt_pos.2 (by linarith)).ne', ?_⟩
    linear_combination -Real.sqrt (1-a) * Real.sq_sqrt (show 0 ≤ 1-a by linarith)
