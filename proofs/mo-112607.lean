import OMAStatements.S_mo_112607

open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_112607.main := by
  refine ⟨fun p hp a ha => ⟨?_, by rintro rfl; simp⟩, ⟨⟨2, by norm_num⟩, 3, by norm_num⟩, fun p => ?_, fun p N => ?_⟩
  · rintro ⟨k, rfl⟩
    by_contra h
    have := sq_pos_of_ne_zero (right_ne_zero_of_mul h)
    zify at hp
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (p:ℤ))]
  · have hs : ((√p : ℝ) : ℂ)^2 = p := by
      rw [← ofReal_pow, Real.sq_sqrt p.cast_nonneg]
      simp
    refine ⟨I * √p, -(I * √p), by ring, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | linear_combination (-(√p : ℂ)^2) * I_sq + hs | linear_combination ((√p : ℂ)^2) * I_sq - hs | simp
  · rw [Int.modEq_iff_dvd, add_sub_assoc, dvd_add_self_left]
