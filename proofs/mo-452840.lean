import OMAStatements.S_mo_452840

open OMA.S_mo_452840

theorem OMA.solution : type_of% @OMA.S_mo_452840.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _ a ha
    rw [Polynomial.derivative_X_pow]
    refine ⟨rfl, ⟨Polynomial.C (a : K), mul_comm _ _⟩, ?_⟩
    rintro ⟨q, hq⟩
    have hc := congrArg (fun f : Polynomial K => f.coeff (a - 1)) hq
    have hlt : a - 1 < a := by omega
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow_mul',
      Nat.not_le.mpr hlt, hlt.ne] at hc
    omega
  · intro d a _
    have h : (∑ i : Fin d, ((a i : ℤ) - 1)) = (∑ i : Fin d, (a i : ℤ)) - (d : ℤ) := by
      rw [Finset.sum_sub_distrib]
      simp
    exact ⟨h, by omega⟩
  · intro a r ha hr
    exact ⟨Nat.div_eq_of_lt hr, Nat.div_eq_of_lt (by omega), Nat.div_self (by omega)⟩
  · intro p _
    rw [Polynomial.derivative_X_pow]
    simp
