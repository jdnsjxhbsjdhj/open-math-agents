import OMAStatements.S_mo_82244

open OMA.S_mo_82244

theorem OMA.solution : type_of% @OMA.S_mo_82244.main := by
  constructor
  · intro n hn
    have hn1 : n ≠ 1 := by
      rintro rfl
      norm_num at hn
    exact (Nat.prime_of_pow_sub_one_prime hn1 hn).2
  · intro p q hp hp2 hq hdvd
    have : Fact q.Prime := ⟨hq⟩
    have hpow : (2 : ZMod q) ^ p = 1 := by
      have h0 : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
      rw [Nat.cast_sub Nat.one_le_two_pow] at h0
      push_cast at h0
      linear_combination h0
    have hodd : Odd p := hp.odd_of_ne_two hp2
    have hq2 : q ≠ 2 := by
      intro h
      rw [h] at hdvd
      have h2 : 2 ^ p = 2 * 2 ^ (p - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hp.one_le]
      have h3 : 0 < 2 ^ (p - 1) := Nat.pos_of_ne_zero (by positivity)
      omega
    have hqodd : Odd q := hq.odd_of_ne_two hq2
    have hord : orderOf (2 : ZMod q) = p := by
      have hd : orderOf (2 : ZMod q) ∣ p := orderOf_dvd_of_pow_eq_one hpow
      rcases (Nat.dvd_prime hp).1 hd with h | h
      · exfalso
        have h21 : (2 : ZMod q) = 1 := orderOf_eq_one_iff.1 h
        have h10 : (1 : ZMod q) = 0 := by linear_combination h21
        exact one_ne_zero h10
      · exact h
    have h2ne : (2 : ZMod q) ≠ 0 := by
      intro h
      rw [h, zero_pow hp.ne_zero] at hpow
      exact zero_ne_one hpow
    have hpq : p ∣ q - 1 := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne)
    have h2q : 2 ∣ q - 1 := by
      obtain ⟨k, hk⟩ := hqodd
      exact ⟨k, by omega⟩
    have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
    have h2p : 2 * p ∣ q - 1 := hcop.mul_dvd_of_dvd_of_dvd h2q hpq
    constructor
    · obtain ⟨k, hk⟩ := h2p
      have hq1 : q = 1 + 2 * p * k := by
        have := hq.one_lt
        omega
      rw [hq1, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by have := hp.two_le; omega)
    · apply (ZMod.exists_sq_eq_two_iff hq2).1
      obtain ⟨m, hm⟩ := hodd
      refine ⟨2 ^ (m + 1), ?_⟩
      have : (2 : ZMod q) ^ (m + 1) * 2 ^ (m + 1) = 2 ^ p * 2 := by
        rw [hm]
        ring
      rw [this, hpow, one_mul]
