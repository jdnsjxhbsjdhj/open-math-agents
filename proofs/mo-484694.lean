import OMAStatements.S_mo_484694

/-!
Source: https://mathoverflow.net/questions/484694
Credit: @Kay0k1

Rank-one semilinear model over a valued field. An isometric Frobenius makes the norm of the multiplier basis independent. A two-sided bounded orbit of a nonzero vector forces unit norm, and unit norm makes every forward orbit constant in norm. This does not construct either stack or identify analytic representations.
-/

open OMA.S_mo_484694

theorem OMA.solution : type_of% @OMA.S_mo_484694.main := by
  intro K _ σ a h
  have powNorm : ∀ (x : K) (n : ℕ), ‖(step σ a)^[n] x‖ = ‖a‖ ^ n * ‖x‖ := by
    intro x n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', step, norm_mul, h, ih, pow_succ]
      ring
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    rw [norm_div, step, norm_mul, h, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hb)]
  · intro ha
    exact ⟨1, one_ne_zero, 1, 1, one_pos, fun n => by simp [powNorm, ha]⟩
  · rintro ⟨x, hx, c, C, hc, bounds⟩
    simp only [powNorm] at bounds
    have xp := norm_pos_iff.mpr hx
    rcases lt_trichotomy ‖a‖ 1 with lt | eq | gt
    · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hc xp) lt
      exact False.elim ((not_lt_of_ge (bounds n).1) ((lt_div_iff₀ xp).mp hn))
    · exact eq
    · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖x‖) gt
      exact False.elim ((not_lt_of_ge (bounds n).2) ((div_lt_iff₀ xp).mp hn))
