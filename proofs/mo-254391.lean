import OMAStatements.S_mo_254391

theorem OMA.solution : type_of% @OMA.S_mo_254391.main := by
  refine ⟨fun p N r hp hN hnd => ?_, fun p q N r hp hq hqp hN => ?_, fun _ _ _ _ hc _ _ => by rw [hc, pow_add], by omega⟩
  · have hpow := pow_ne_zero r hp.out.ne_zero
    exact ⟨by rw [padicValNat.mul (by omega) hpow, padicValNat.eq_zero_of_not_dvd hnd, padicValNat.prime_pow, zero_add], Nat.mul_div_cancel N (by positivity)⟩
  · rw [padicValNat.mul (by omega) (pow_ne_zero r hp.out.ne_zero), padicValNat.eq_zero_of_not_dvd fun hd => hqp ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).1 (hq.out.dvd_of_dvd_pow hd)), add_zero]
