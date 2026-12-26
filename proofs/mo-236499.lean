import OMAStatements.S_mo_236499

open PowerSeries

private theorem theta_coeff (R : Type) [CommRing R] (f : PowerSeries R) (n : ℕ) :
    coeff n (X * derivative R f) = (n : R) * coeff n f := by
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative]
    rw [Nat.cast_succ, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_236499.main := by
  refine ⟨theta_coeff, ?_, ?_, ?_⟩
  · intro R _ f g
    rw [(derivative R).leibniz, smul_eq_mul, smul_eq_mul, mul_add]
    ring
  · intro K _ _ f
    constructor
    · intro h
      ext n
      cases n with
      | zero => simp
      | succ n =>
        have hz : (↑(n + 1) : K) * coeff (n + 1) f = 0 := by
          rw [← theta_coeff, h]
          simp
        have hn : (↑(n + 1) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        simpa using (mul_eq_zero.mp hz).resolve_left hn
    · intro h
      rw [h]
      simp
  · intro R _ f g h
    ext n
    have hs := congrArg (coeff (n + 1)) h
    simpa only [coeff_succ_X_mul] using hs
