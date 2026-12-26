import OMAReductions.R_mo_326123_R1

-- Reduction mo-326123.R1.H2.R1 of step mo-326123.R1.H2 (MathOverflow 326123 / OEIS A006517)
-- Credit: @bigdegenenergy
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
Arithmetic reduction of the unknown-Wieferich-prime case `mo-326123.R1.H2`.

Suppose `n > 0`, `n ∣ 2 ^ n + 2`, `p` is a Wieferich prime (`p ^ 2 ∣ 2 ^ (p - 1) - 1`), and
`p ^ 2 ∣ n`. We prove unconditionally:
* `n % 4 = 2` (no odd `n > 1` divides `2 ^ n + 2`, and `4 ∤ n`).
* Every odd prime divisor `q` of `n` (in particular `p`) satisfies `orderOf (2 : ZMod q) % 4 = 2`
  and `q % 8 = 1 ∨ q % 8 = 3` (since `-2` is a square modulo `q`, ruling out all Wieferich primes
  with `p ≡ 5, 7 (mod 8)` or `orderOf (2 : ZMod p) % 4 ≠ 2`).
* Letting `u = (p - 1) / 2 ^ (p - 1).factorization 2` be the odd part of `p - 1`, we have the
  sharp congruence `p ^ 2 ∣ 2 ^ u + 1`. For `p % 8 = 3` this reads `p ^ 2 ∣ 2 ^ ((p - 1) / 2) + 1`;
  for `p % 8 = 1` it additionally forces `p ^ 2 ∣ 2 ^ ((p - 1) / 4) - 1`.
* Writing `n = p ^ 2 * m`, the cofactor satisfies `m % 4 = 2` and `p ^ 2 ∣ 2 ^ (m - 1) + 1`;
  once `10000 ≤ p`, size plus the exclusion of prime divisors `5` and `17` force `38 ≤ m`.

This splits `mo-326123.R1.H2` into:
* `H1`: no prime `p < 10000` with `p % 8 = 1 ∨ p % 8 = 3` is a Wieferich prime.
* `H2`: no counterexample with `10000 ≤ p` and `p % 8 = 3`.
* `H3`: no counterexample with `10000 ≤ p` and `p % 8 = 1`.
-/

namespace OMA.R_mo_326123_R1_H2_R1

/-- If every prime factor of `n > 0` is `1` modulo `M ≥ 2`, then so is `n`. -/
private theorem mod_eq_one_of_prime_factors (M : ℕ) (hM : 2 ≤ M) :
    ∀ n : ℕ, 0 < n → (∀ q : ℕ, q.Prime → q ∣ n → q % M = 1) → n % M = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hq
    rcases Nat.lt_or_ge n 2 with h1 | h1
    · have : n = 1 := by omega
      subst this
      exact Nat.mod_eq_of_lt (by omega)
    · have hmin := Nat.minFac_prime (show n ≠ 1 by omega)
      obtain ⟨k, hk⟩ := Nat.minFac_dvd n
      have hkpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · rw [h0, mul_zero] at hk
          omega
        · exact h0
      have hklt : k < n := by
        rw [hk]
        have : 2 ≤ n.minFac := hmin.two_le
        nlinarith
      have hk1 : k % M = 1 :=
        ih k hklt hkpos fun q hq' hqk => hq q hq' (by rw [hk]; exact Dvd.dvd.mul_left hqk _)
      have hp1 : n.minFac % M = 1 := hq _ hmin ⟨k, hk⟩
      rw [hk, Nat.mul_mod, hp1, hk1]
      exact Nat.mod_eq_of_lt (by omega)

/-- No odd integer `n > 1` divides `2 ^ n + 2`. -/
private theorem odd_not_dvd (n : ℕ) (hn1 : 1 < n) (hodd : Odd n) (h : n ∣ 2 ^ n + 2) : False := by
  obtain ⟨s, m, hm, hsm⟩ := Nat.exists_eq_two_pow_mul_odd (show n - 1 ≠ 0 by omega)
  have hM : 2 ≤ 2 ^ (s + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have key : ∀ q : ℕ, q.Prime → q ∣ n → q % 2 ^ (s + 1) = 1 := by
    intro q hqq hqn
    have := Fact.mk hqq
    have hq2 : q ≠ 2 := by
      rintro rfl
      obtain ⟨c, hc⟩ := hodd
      omega
    have h2ne : (2 : ZMod q) ≠ 0 := by
      intro h2
      have h2' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h2
      have hdv := (ZMod.natCast_eq_zero_iff 2 q).1 h2'
      have := Nat.le_of_dvd (by norm_num) hdv
      have := hqq.two_le
      omega
    have h1 : (2 : ZMod q) ^ (n - 1) = -1 := by
      have hm1 : q ∣ 2 ^ ((n - 1) + 1) + 2 := by
        rw [Nat.sub_add_cancel (by omega)]
        exact hqn.trans h
      exact OMA.R_mo_326123_R1.two_pow_eq_neg_one hm1 (Ne.isUnit h2ne)
    have hx : ((2 : ZMod q) ^ m) ^ 2 ^ s = -1 := by
      rw [← pow_mul, mul_comm, ← hsm]
      exact h1
    have hne1 : (-1 : ZMod q) ≠ 1 := by
      intro h'
      apply h2ne
      linear_combination -h'
    have hord : orderOf ((2 : ZMod q) ^ m) = 2 ^ (s + 1) := by
      apply orderOf_eq_prime_pow
      · rw [hx]
        exact hne1
      · rw [pow_succ, pow_mul, hx]
        norm_num
    have hdv : orderOf ((2 : ZMod q) ^ m) ∣ q - 1 :=
      ZMod.orderOf_dvd_card_sub_one (pow_ne_zero _ h2ne)
    rw [hord] at hdv
    obtain ⟨c, hc⟩ := hdv
    have hq1 : q = 2 ^ (s + 1) * c + 1 := by have := hqq.two_le; omega
    rw [hq1, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hn := mod_eq_one_of_prime_factors (2 ^ (s + 1)) hM n (by omega) key
  have hdvd : 2 ^ (s + 1) ∣ n - 1 := by
    have := Nat.div_add_mod n (2 ^ (s + 1))
    rw [hn] at this
    exact ⟨n / 2 ^ (s + 1), by omega⟩
  rw [hsm, pow_succ] at hdvd
  have h2m : 2 ∣ m := Nat.dvd_of_mul_dvd_mul_left (by positivity) hdvd
  obtain ⟨c, hc⟩ := hm
  omega

/-- Every `n > 1` dividing `2 ^ n + 2` satisfies `n % 4 = 2`. -/
private theorem mod_four_eq_two {n : ℕ} (hn1 : 1 < n) (hdvd : n ∣ 2 ^ n + 2) : n % 4 = 2 := by
  have heven : n % 2 = 0 := by
    by_contra h
    exact odd_not_dvd n hn1 (Nat.odd_iff.2 (by omega)) hdvd
  have hnot4 : ¬ 4 ∣ n := by
    intro h4
    have h4' : 4 ∣ 2 ^ n + 2 := h4.trans hdvd
    have hn4 : 4 ≤ n := Nat.le_of_dvd (by omega) h4
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [pow_add] at h4'
    norm_num at h4'
    omega
  omega

/-- Every odd prime factor `q` of `n` (with `n % 4 = 2` and `n ∣ 2 ^ n + 2`) satisfies
`q % 8 = 1 ∨ q % 8 = 3` and `orderOf (2 : ZMod q) % 4 = 2`. -/
private theorem odd_prime_factor_props {n q : ℕ} (hn4 : n % 4 = 2) (hdvd : n ∣ 2 ^ n + 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqn : q ∣ n) :
    (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 := by
  have := Fact.mk hq
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h2
    have h2' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h2
    have hdv := (ZMod.natCast_eq_zero_iff 2 q).1 h2'
    have := Nat.le_of_dvd (by norm_num) hdv
    have := hq.two_le
    omega
  have h1 : (2 : ZMod q) ^ (n - 1) = -1 := by
    have hm1 : q ∣ 2 ^ ((n - 1) + 1) + 2 := by
      rw [Nat.sub_add_cancel (by omega)]
      exact hqn.trans hdvd
    exact OMA.R_mo_326123_R1.two_pow_eq_neg_one hm1 (Ne.isUnit h2ne)
  have hmod8 : q % 8 = 1 ∨ q % 8 = 3 := by
    apply (ZMod.exists_sq_eq_neg_two_iff hq2).1
    refine ⟨(2 : ZMod q) ^ (n / 2), ?_⟩
    have hn2 : n / 2 + n / 2 = n := by omega
    have hpow : (2 : ZMod q) ^ (n / 2) * (2 : ZMod q) ^ (n / 2) = (2 : ZMod q) ^ n := by
      rw [← pow_add, hn2]
    rw [hpow, show n = (n - 1) + 1 by omega, pow_succ, h1]
    ring
  have hne1 : (-1 : ZMod q) ≠ 1 := by
    intro h'
    apply h2ne
    linear_combination -h'
  have hd1 : orderOf (2 : ZMod q) ∣ 2 * (n - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, h1]
    norm_num
  have hnd : ¬ orderOf (2 : ZMod q) ∣ n - 1 := by
    intro h
    have hpow := orderOf_dvd_iff_pow_eq_one.1 h
    rw [h1] at hpow
    exact hne1 hpow
  have h2dvd : 2 ∣ orderOf (2 : ZMod q) := by
    by_contra h2
    have hcop : Nat.Coprime (orderOf (2 : ZMod q)) 2 :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2 |>.symm
    exact hnd (hcop.dvd_of_dvd_mul_left hd1)
  have hnot4 : ¬ 4 ∣ orderOf (2 : ZMod q) := by
    intro h4
    have h4' : 4 ∣ 2 * (n - 1) := h4.trans hd1
    omega
  exact ⟨hmod8, by omega⟩

/-- For an odd Wieferich prime `p` with `p ^ 2 ∣ n` and `n ∣ 2 ^ n + 2` (`n % 4 = 2`),
the odd part `u = (p - 1) / 2 ^ (p - 1).factorization 2` satisfies `p ^ 2 ∣ 2 ^ u + 1`. -/
private theorem odd_part_wieferich {n p : ℕ} (hn4 : n % 4 = 2) (hdvd : n ∣ 2 ^ n + 2)
    (hp : p.Prime) (hp2 : p ≠ 2) (hw : p ^ 2 ∣ 2 ^ (p - 1) - 1) (hsq : p ^ 2 ∣ n) :
    p ^ 2 ∣ 2 ^ ((p - 1) / 2 ^ (p - 1).factorization 2) + 1 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hcop2 : Nat.Coprime 2 (p ^ 2) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
  set u₂ : (ZMod (p ^ 2))ˣ := ZMod.unitOfCoprime 2 hcop2 with hu₂def
  have hu₂ : ((u₂ : ZMod (p ^ 2))) = 2 := by
    rw [hu₂def, ZMod.coe_unitOfCoprime]
    norm_num
  have hM : p ^ 2 ∣ 2 ^ ((n - 1) + 1) + 2 := by
    rw [Nat.sub_add_cancel (by omega)]
    exact hsq.trans hdvd
  have h2nm : (2 : ZMod (p ^ 2)) ^ (n - 1) = -1 :=
    OMA.R_mo_326123_R1.two_pow_eq_neg_one hM (hu₂ ▸ u₂.isUnit)
  have hun : u₂ ^ (n - 1) = -1 := by
    ext
    rw [Units.val_pow_eq_pow_val, hu₂, h2nm, Units.val_neg, Units.val_one]
  have h2p : (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
    have h0 : ((2 ^ (p - 1) - 1 : ℕ) : ZMod (p ^ 2)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 hw
    rw [Nat.cast_sub Nat.one_le_two_pow] at h0
    push_cast at h0
    exact sub_eq_zero.1 h0
  have hup : u₂ ^ (p - 1) = 1 := by
    ext
    rw [Units.val_pow_eq_pow_val, hu₂, h2p, Units.val_one]
  have hne1 : (-1 : (ZMod (p ^ 2))ˣ) ≠ 1 := by
    intro h
    have hv : (-1 : ZMod (p ^ 2)) = 1 := by
      have := congrArg (fun v : (ZMod (p ^ 2))ˣ => (v : ZMod (p ^ 2))) h
      simpa using this
    have h20 : ((2 : ℕ) : ZMod (p ^ 2)) = 0 := by
      push_cast
      linear_combination -hv
    have hd2 : p ^ 2 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (p ^ 2)).1 h20
    have := Nat.le_of_dvd (by norm_num) hd2
    nlinarith
  set d := orderOf u₂ with hddef
  have hd_n : d ∣ 2 * (n - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hun, neg_one_sq]
  have hd_not_n : ¬ d ∣ n - 1 := by
    intro h
    have := orderOf_dvd_iff_pow_eq_one.1 h
    rw [hun] at this
    exact hne1 this
  have h2d : 2 ∣ d := by
    by_contra h2
    have hcop : Nat.Coprime d 2 :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2 |>.symm
    exact hd_not_n (hcop.dvd_of_dvd_mul_left hd_n)
  have hnot4d : ¬ 4 ∣ d := by
    intro h4
    have : 4 ∣ 2 * (n - 1) := h4.trans hd_n
    omega
  set k := d / 2 with hkdef
  have hd2k : d = 2 * k := by omega
  have hkodd : Odd k := Nat.odd_iff.2 (by omega)
  have hkn : k ∣ n - 1 := by
    have : 2 * k ∣ 2 * (n - 1) := hd2k ▸ hd_n
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) this
  obtain ⟨r, hr⟩ := hkn
  have hrodd : Odd r := by
    have hkr : (k * r) % 2 = 1 := by rw [← hr]; omega
    have hk1 : k % 2 = 1 := Nat.odd_iff.1 hkodd
    rw [Nat.mul_mod, hk1, one_mul, Nat.mod_mod] at hkr
    exact Nat.odd_iff.2 hkr
  have huk : u₂ ^ k = -1 := by
    have hx2 : (u₂ ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, ← hd2k, hddef, pow_orderOf_eq_one]
    obtain ⟨t, ht⟩ := hrodd
    have hcalc : u₂ ^ (n - 1) = u₂ ^ k := by
      rw [hr, pow_mul, ht, pow_add, pow_mul, hx2, one_pow, one_mul, pow_one]
    rw [← hcalc, hun]
  set e := (p - 1).factorization 2 with hedef
  set u := (p - 1) / 2 ^ e with hudef
  have hpm1 : 2 ^ e * u = p - 1 := by
    have := Nat.ordProj_mul_ordCompl_eq_self (p - 1) 2
    simpa [hedef, hudef] using this
  have huodd : ¬ 2 ∣ u := by
    have := Nat.not_dvd_ordCompl Nat.prime_two (show p - 1 ≠ 0 by omega)
    simpa [hedef, hudef] using this
  have hdp : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hup
  have hkp : k ∣ 2 ^ e * u := by
    have h1 : k ∣ d := ⟨2, by omega⟩
    rw [hpm1]
    exact h1.trans hdp
  have hcopk : Nat.Coprime k (2 ^ e) := by
    apply Nat.Coprime.pow_right
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by
      obtain ⟨c, hc⟩ := hkodd; omega)).symm
  have hku : k ∣ u := hcopk.dvd_of_dvd_mul_left hkp
  obtain ⟨s, hs⟩ := hku
  have hsodd : Odd s := by
    apply Nat.odd_iff.2
    by_contra h2s
    apply huodd
    rw [hs]
    exact dvd_mul_of_dvd_right (by omega) k
  have huu : u₂ ^ u = -1 := by
    rw [hs, pow_mul, huk, hsodd.neg_one_pow]
  have h2u : (2 : ZMod (p ^ 2)) ^ u = -1 := by
    have := congrArg (fun v : (ZMod (p ^ 2))ˣ => (v : ZMod (p ^ 2))) huu
    simpa [Units.val_pow_eq_pow_val, hu₂] using this
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [h2u]
  ring

/-- When `p % 8 = 3`, the odd part of `p - 1` is `(p - 1) / 2`. -/
private theorem odd_part_mod_eight_three {p : ℕ} (hp8 : p % 8 = 3) :
    (p - 1) / 2 ^ (p - 1).factorization 2 = (p - 1) / 2 := by
  have h1 : p - 1 = 2 ^ 1 * ((p - 1) / 2) := by omega
  have hnot2 : ¬ 2 ∣ (p - 1) / 2 := by omega
  have := Nat.ordCompl_pow_mul_of_not_dvd 1 Nat.prime_two hnot2
  rw [← h1] at this
  simpa using this

/-- When `p % 8 = 1` and `p ^ 2 ∣ 2 ^ u + 1` (with `u` the odd part of `p - 1`),
we have `p ^ 2 ∣ 2 ^ ((p - 1) / 4) - 1`. -/
private theorem quarter_wieferich_of_mod_eight_one {p : ℕ} (hp8 : p % 8 = 1) (hp1 : 1 < p)
    (hu : p ^ 2 ∣ 2 ^ ((p - 1) / 2 ^ (p - 1).factorization 2) + 1) :
    p ^ 2 ∣ 2 ^ ((p - 1) / 4) - 1 := by
  set e := (p - 1).factorization 2 with hedef
  set u := (p - 1) / 2 ^ e with hudef
  have hpm1 : 2 ^ e * u = p - 1 := by
    have := Nat.ordProj_mul_ordCompl_eq_self (p - 1) 2
    simpa [hedef, hudef] using this
  have h8 : 2 ^ 3 ∣ p - 1 := by omega
  have he3 : 3 ≤ e := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).1 h8
  have hq : (p - 1) / 4 = 2 * u * 2 ^ (e - 3) := by
    have h4 : 2 ^ e = 4 * 2 * 2 ^ (e - 3) := by
      calc 2 ^ e = 2 ^ ((e - 3) + 3) := by congr 1; omega
        _ = 4 * 2 * 2 ^ (e - 3) := by rw [pow_add]; ring
    have hpm : p - 1 = 4 * (2 * u * 2 ^ (e - 3)) := by
      rw [← hpm1, h4]
      ring
    rw [hpm, Nat.mul_div_cancel_left _ (by norm_num)]
  have h2u : (2 : ZMod (p ^ 2)) ^ u = -1 := by
    have h0 : ((2 ^ u + 1 : ℕ) : ZMod (p ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hu
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have h2q : (2 : ZMod (p ^ 2)) ^ ((p - 1) / 4) = 1 := by
    rw [hq, pow_mul, mul_comm 2 u, pow_mul, h2u]
    norm_num
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  rw [h2q, sub_self]

/-- Cofactor congruence: if `n = p ^ 2 * m` with `n % 4 = 2`, `n ∣ 2 ^ n + 2`, and `p` an odd
Wieferich prime, then `m % 4 = 2` and `p ^ 2 ∣ 2 ^ (m - 1) + 1`. -/
private theorem cofactor_props {m p : ℕ} (hn4 : (p ^ 2 * m) % 4 = 2)
    (hdvd : p ^ 2 * m ∣ 2 ^ (p ^ 2 * m) + 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hw : p ^ 2 ∣ 2 ^ (p - 1) - 1) :
    m % 4 = 2 ∧ p ^ 2 ∣ 2 ^ (m - 1) + 1 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | ho
    · exact absurd rfl hp2
    · exact ho
  have hp2mod4 : p ^ 2 % 4 = 1 := by
    have : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases this with h | h <;> rw [sq, Nat.mul_mod, h]
  have hm4 : m % 4 = 2 := by
    rw [Nat.mul_mod, hp2mod4, one_mul, Nat.mod_mod] at hn4
    exact hn4
  have hm2 : 2 ≤ m := by omega
  have hcop2 : Nat.Coprime 2 (p ^ 2) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
  set u₂ : (ZMod (p ^ 2))ˣ := ZMod.unitOfCoprime 2 hcop2 with hu₂def
  have hu₂ : ((u₂ : ZMod (p ^ 2))) = 2 := by
    rw [hu₂def, ZMod.coe_unitOfCoprime]
    norm_num
  have hM : p ^ 2 ∣ 2 ^ ((p ^ 2 * m - 1) + 1) + 2 := by
    have hpos : 1 ≤ p ^ 2 * m := by nlinarith
    rw [Nat.sub_add_cancel hpos]
    exact (dvd_mul_right (p ^ 2) m).trans hdvd
  have h2nm : (2 : ZMod (p ^ 2)) ^ (p ^ 2 * m - 1) = -1 :=
    OMA.R_mo_326123_R1.two_pow_eq_neg_one hM (hu₂ ▸ u₂.isUnit)
  have h2p : (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
    have h0 : ((2 ^ (p - 1) - 1 : ℕ) : ZMod (p ^ 2)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 hw
    rw [Nat.cast_sub Nat.one_le_two_pow] at h0
    push_cast at h0
    exact sub_eq_zero.1 h0
  have hexp : p ^ 2 * m - 1 = (p - 1) * ((p + 1) * m) + (m - 1) := by
    zify [show 1 ≤ p ^ 2 * m by nlinarith, show 1 ≤ p by omega, show 1 ≤ m by omega]
    ring
  have h2m : (2 : ZMod (p ^ 2)) ^ (m - 1) = -1 := by
    rw [hexp, pow_add, pow_mul, h2p, one_pow, one_mul] at h2nm
    exact h2nm
  have hd : p ^ 2 ∣ 2 ^ (m - 1) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h2m]
    ring
  exact ⟨hm4, hd⟩

/-- Once `10000 ≤ p`, the cofactor `m` satisfies `38 ≤ m`. -/
private theorem cofactor_ge_38 {m p : ℕ} (hp10000 : 10000 ≤ p) (hm4 : m % 4 = 2)
    (hpm : p ^ 2 ∣ 2 ^ (m - 1) + 1)
    (hfac : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 2 * m →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2) :
    38 ≤ m := by
  have hle : p ^ 2 ≤ 2 ^ (m - 1) + 1 := Nat.le_of_dvd (Nat.succ_pos _) hpm
  have h28 : 28 ≤ m := by
    by_contra hlt
    have hm26 : m - 1 ≤ 26 := by omega
    have hpow : 2 ^ (m - 1) ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) hm26
    have hsq : 10000 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp10000 2
    norm_num at hpow hsq
    omega
  have hne30 : m ≠ 30 := by
    intro h30
    have h5 : 5 ∣ p ^ 2 * m := by rw [h30]; exact dvd_mul_of_dvd_right (by norm_num) _
    have hres := (hfac 5 (by norm_num) (by norm_num) h5).1
    omega
  have hne34 : m ≠ 34 := by
    intro h34
    have h17 : 17 ∣ p ^ 2 * m := by rw [h34]; exact dvd_mul_of_dvd_right (by norm_num) _
    have hord4 := (hfac 17 (by norm_num) (by norm_num) h17).2
    have h28_17 : (2 : ZMod 17) ^ 8 = 1 := by decide +kernel
    have hd8 : orderOf (2 : ZMod 17) ∣ 8 := orderOf_dvd_of_pow_eq_one h28_17
    have hle8 : orderOf (2 : ZMod 17) ≤ 8 := Nat.le_of_dvd (by norm_num) hd8
    have hord2 : orderOf (2 : ZMod 17) = 2 := by
      have : orderOf (2 : ZMod 17) = 2 ∨ orderOf (2 : ZMod 17) = 6 := by omega
      rcases this with h | h
      · exact h
      · rw [h] at hd8; norm_num at hd8
    have h22 : (2 : ZMod 17) ^ 2 = 1 := by
      rw [← hord2, pow_orderOf_eq_one]
    exact absurd h22 (by decide +kernel)
  omega

/-- No prime `p < 10000` with `p % 8 = 1 ∨ p % 8 = 3` is a Wieferich prime. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p < 10000 → (p % 8 = 1 ∨ p % 8 = 3) → ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1

/-- Open case `p % 8 = 3` (`10000 ≤ p`): no `n = p ^ 2 * m ∣ 2 ^ n + 2` with
`p ^ 2 ∣ 2 ^ ((p - 1) / 2) + 1`, `m % 4 = 2`, `38 ≤ m`, `p ^ 2 ∣ 2 ^ (m - 1) + 1`,
and every odd prime divisor `q ∣ n` having `q % 8 ∈ {1, 3}` and `orderOf (2 : ZMod q) % 4 = 2`. -/
def H2 : Prop :=
  ∀ m p : ℕ, p.Prime → 10000 ≤ p → p % 8 = 3 → p ^ 2 ∣ 2 ^ ((p - 1) / 2) + 1 →
    m % 4 = 2 → 38 ≤ m → p ^ 2 ∣ 2 ^ (m - 1) + 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 2 * m →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2) →
    ¬ (p ^ 2 * m ∣ 2 ^ (p ^ 2 * m) + 2)

/-- Open case `p % 8 = 1` (`10000 ≤ p`): no `n = p ^ 2 * m ∣ 2 ^ n + 2` with
`p ^ 2 ∣ 2 ^ ((p - 1) / 4) - 1`, `p ^ 2 ∣ 2 ^ ((p - 1) / 2 ^ (p - 1).factorization 2) + 1`,
`m % 4 = 2`, `38 ≤ m`, `p ^ 2 ∣ 2 ^ (m - 1) + 1`, and every odd prime divisor `q ∣ n` having
`q % 8 ∈ {1, 3}` and `orderOf (2 : ZMod q) % 4 = 2`. -/
def H3 : Prop :=
  ∀ m p : ℕ, p.Prime → 10000 ≤ p → p % 8 = 1 →
    p ^ 2 ∣ 2 ^ ((p - 1) / 4) - 1 →
    p ^ 2 ∣ 2 ^ ((p - 1) / 2 ^ (p - 1).factorization 2) + 1 →
    m % 4 = 2 → 38 ≤ m → p ^ 2 ∣ 2 ^ (m - 1) + 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 2 * m →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2) →
    ¬ (p ^ 2 * m ∣ 2 ^ (p ^ 2 * m) + 2)

theorem main : H1 → H2 → H3 → OMA.R_mo_326123_R1.H2 := by
  intro h1 h2 h3 n p hn hdvd hp _ _ hw hsq
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hw
  have hn1 : 1 < n := by
    have hle := Nat.le_of_dvd hn hsq
    have := hp.two_le
    nlinarith
  have hn4 : n % 4 = 2 := mod_four_eq_two hn1 hdvd
  have hfac_n : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ n →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 :=
    fun q hq hq2 hqn => odd_prime_factor_props hn4 hdvd hq hq2 hqn
  have hp_dvd_n : p ∣ n := (dvd_pow_self p (by norm_num)).trans hsq
  have hp8 : p % 8 = 1 ∨ p % 8 = 3 := (hfac_n p hp hp2 hp_dvd_n).1
  have hp10000 : 10000 ≤ p := by
    by_contra hlt
    exact h1 p hp (by omega) hp8 hw
  have hoddw : p ^ 2 ∣ 2 ^ ((p - 1) / 2 ^ (p - 1).factorization 2) + 1 :=
    odd_part_wieferich hn4 hdvd hp hp2 hw hsq
  obtain ⟨m, rfl⟩ := hsq
  obtain ⟨hm4, hpm⟩ := cofactor_props hn4 hdvd hp hp2 hw
  have hm38 : 38 ≤ m := cofactor_ge_38 hp10000 hm4 hpm hfac_n
  rcases hp8 with h81 | h83
  · have hq4 : p ^ 2 ∣ 2 ^ ((p - 1) / 4) - 1 :=
      quarter_wieferich_of_mod_eight_one h81 hp.one_lt hoddw
    exact h3 m p hp hp10000 h81 hq4 hoddw hm4 hm38 hpm hfac_n hdvd
  · rw [odd_part_mod_eight_three h83] at hoddw
    exact h2 m p hp hp10000 h83 hoddw hm4 hm38 hpm hfac_n hdvd

end OMA.R_mo_326123_R1_H2_R1
