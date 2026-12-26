import OMAStatements.S_mo_250993

open OMA.S_mo_250993

theorem OMA.solution : type_of% @OMA.S_mo_250993.main := by
  intro V _ _ a b x y hp ho hn
  by_cases hy : y = 0
  · subst y
    simp at ho hn
    have ha : a ≠ 0 := by
      intro h
      rw [h] at hp
      nlinarith [sq_nonneg ‖x‖]
    exact False.elim (hn (ho.resolve_left ha))
  have h := norm_inner_le_norm (𝕜 := ℝ) x y
  rw [← ho, Real.norm_eq_abs] at h
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, mul_pow] at hs
  have hy2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
  exact lt_of_mul_lt_mul_left (hs.trans_lt (mul_lt_mul_of_pos_right hp hy2)) (sq_nonneg a)
