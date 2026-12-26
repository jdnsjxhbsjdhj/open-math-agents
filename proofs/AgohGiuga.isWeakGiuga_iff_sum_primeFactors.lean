import FormalConjectures.Wikipedia.AgohGiuga

/-! Shorter proof of `AgohGiuga.isWeakGiuga_iff_sum_primeFactors`.

Write `T = ∑ i ∈ Ioo 0 n, i ^ φ n` and `S = ∑ p ∈ n.primeFactors, n / p`. For every `n > 1` we have `n ∣ T + S`
(`k` below), squarefree or not, so `n ∣ 1 + T` iff `S` is `1` modulo `n`, which is the claim multiplied by `n`.
To see `n ∣ T + S`, work modulo a prime power `p ^ (k + 1) ∣ n`:
* `i ^ φ n` is `0` if `p ∣ i` (as `k + 1 ≤ φ n`) and `1` otherwise (Euler), so `T = n - n / p = - n / p`;
* `n / q` vanishes for each prime factor `q ≠ p`, so `S = n / p`. -/

open Nat Finset

theorem OMA.solution : type_of% @AgohGiuga.isWeakGiuga_iff_sum_primeFactors := by
  intro n hn
  have h1 := hn.1
  have h2 : 0 < n := by omega
  have k : n ∣ ∑ i ∈ Ioo 0 n, i ^ φ n + ∑ p ∈ n.primeFactors, n / p := by
    refine (dvd_iff_prime_pow_dvd_dvd _ _).2 fun p k hp hk => ?_
    obtain _ | k := k
    · simp
    have h0 := totient_pos.2 h2
    have hd := totient_dvd_of_dvd hk
    have hl := le_of_dvd h0 hd
    rw [totient_prime_pow_succ hp] at hl
    -- modulo `p ^ (k + 1)`, each `i` contributes `1` once the multiples of `p` are added back
    have hT := sum_congr (rfl : Ioc 0 n = _) fun i _ =>
      show (i : ZMod (p ^ (k + 1))) ^ φ n + (if p ∣ i then 1 else 0) = 1 by
        split_ifs with h
        · rw [← cast_pow, (ZMod.natCast_eq_zero_iff _ _).2 ((pow_dvd_pow p ((Nat.lt_pow_self hp.one_lt).trans_le
            ((Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hp.one_lt)).trans hl))).trans (pow_dvd_pow_of_dvd h _)), zero_add]
        · obtain ⟨c, hc⟩ := hd
          have := (ZMod.natCast_eq_natCast_iff _ _ _).2
            (ModEq.pow_totient ((hp.coprime_iff_not_dvd.2 h).symm.pow_right (k + 1)))
          simp_all [pow_mul]
    rw [sum_add_distrib, ← sum_Ioo_add_eq_sum_Ioc h2] at hT
    rw [← add_sum_erase _ _ (mem_primeFactors.2 ⟨hp, (dvd_pow_self p k.succ_ne_zero).trans hk, h2.ne'⟩), ← add_assoc]
    refine dvd_add ?_ (dvd_sum fun q hq => ?_)
    · rw [← ZMod.natCast_eq_zero_iff]
      simpa [Nat.Ioc_filter_dvd_card_eq_div, (ZMod.natCast_eq_zero_iff _ _).2 hk, h0.ne'] using hT
    · simp_all [dvd_div_iff_mul_dvd, Coprime.mul_dvd_of_dvd_of_dvd, coprime_primes]
  -- clear denominators: the rational condition says `S = m * n + 1`
  have h0 : (n : ℚ) ≠ 0 := by positivity
  have hS : ∑ p ∈ n.primeFactors, (1 / p : ℚ) = (∑ p ∈ n.primeFactors, n / p : ℕ) / n := by
    rw [cast_sum, sum_div]
    exact sum_congr rfl fun p hp => by
      rw [cast_div_charZero (dvd_of_mem_primeFactors hp), div_right_comm, div_self h0]
  rw [AgohGiuga.IsWeakGiuga, and_iff_right hn]
  simp_rw [hS, ← sub_div, div_eq_iff h0, sub_eq_iff_eq_add]
  norm_cast
  generalize ∑ p ∈ n.primeFactors, n / p = S at *
  refine ⟨fun h => ⟨S / n, ?_⟩, fun ⟨m, e⟩ => ?_⟩
  · rw [← mod_eq_of_lt h1, ← show S % n = 1 % n from ModEq.add_left_cancel' _
      ((modEq_zero_iff_dvd.2 k).trans (modEq_zero_iff_dvd.2 (add_comm 1 _ ▸ h)).symm), div_add_mod']
  · rw [e, add_left_comm] at k
    exact add_comm 1 _ ▸ (Nat.dvd_add_right (dvd_mul_left n m)).1 k
