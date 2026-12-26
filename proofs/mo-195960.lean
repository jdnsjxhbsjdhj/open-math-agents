import OMAStatements.S_mo_195960

open OMA.S_mo_195960

theorem OMA.solution : type_of% @OMA.S_mo_195960.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _ k hk y y'
    have ne : ∀ n : ℕ, (Polynomial.X ^ k : Polynomial R) ^ n ≠ 0 := by
      intro n
      rw [← pow_mul]
      exact (Polynomial.monic_X_pow _).ne_zero
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [IsLocalization.Away.algebraMap_isUnit_iff y']
      rintro ⟨n, hn⟩
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero] at hn
      simp only [y', Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, zero_add] at hn
      exact ne n hn
    · rw [IsLocalization.Away.algebraMap_isUnit_iff y]
      rintro ⟨n, q, hq⟩
      have := congrArg (Polynomial.eval (-(Polynomial.X ^ k : Polynomial R))) hq
      simp only [y, y', Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, neg_add_cancel, zero_mul] at this
      rw [neg_pow] at this
      exact ne n ((IsUnit.mul_right_eq_zero (isUnit_one.neg.pow n)).1 this)
    · refine ⟨(Polynomial.algEquivAevalXAddC (Polynomial.X ^ k : Polynomial R)).toRingEquiv, ?_, ?_⟩
      · simp [y, y']
      · intro c
        simp
    · simp [y, y', zero_pow hk.ne']
  · intro A _ v f
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  · intro p hp
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have : (q + 1) ^ 2 - 1 = q * (q + 2) := by
      have : (q + 1) ^ 2 = q * (q + 2) + 1 := by ring
      omega
    rw [this, Nat.add_sub_cancel]
    ring
