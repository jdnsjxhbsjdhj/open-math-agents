import OMAStatements.S_mo_335195

/-!
Source: https://mathoverflow.net/questions/335195
Credit: @Kay0k1

Why O/m^k is not a D-module and what survives: in Q[X] with m = (X), the derivation maps m^k into m^(k-1) but not into m^k (the derivative of X^k is not divisible by X^k for k >= 1). Hence d/dX only induces maps O/m^k -> O/m^(k-1), so truncated solutions form a pro-system rather than a single Hom of D-modules. Scope: one variable, polynomial ring over Q; no derived Hom or holonomic modules are formalized.
-/

theorem OMA.solution : type_of% @OMA.S_mo_335195.main := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  constructor
  · rintro f ⟨g, rfl⟩
    rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow]
    simp only [Nat.add_sub_cancel]
    exact dvd_add (Dvd.dvd.mul_right (Dvd.dvd.mul_left dvd_rfl _) _)
      (Dvd.dvd.mul_right (pow_dvd_pow Polynomial.X (Nat.le_succ m)) _)
  · intro h
    rw [Polynomial.derivative_X_pow] at h
    simp only [Nat.add_sub_cancel] at h
    first | rw [← Polynomial.C_eq_natCast] at h | skip
    have h2 := (Polynomial.X_pow_dvd_iff.mp h) m (by omega)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one] at h2
    exact absurd h2 (Nat.cast_ne_zero.mpr (by omega))
