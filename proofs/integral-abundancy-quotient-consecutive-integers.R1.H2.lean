import OMAReductions.R_integral_abundancy_quotient_consecutive_integers_R1
import Mathlib.Tactic

namespace OMA.P_integral_abundancy_quotient_consecutive_integers_R1_H2

open ArithmeticFunction Finset Nat
open scoped sigma

/-- For any prime `p` and exponent `e`, `(p - 1) * σ 1 (p ^ e) + 1 = p ^ (e + 1)`. -/
private lemma mul_sigma_prime_pow {p e : ℕ} (hp : p.Prime) :
    (p - 1) * σ 1 (p ^ e) + 1 = p ^ (e + 1) := by
  have hp1 : 1 ≤ p := hp.one_le
  rw [sigma_one_apply, Nat.divisors_prime_pow hp, sum_map, Function.Embedding.coeFn_mk]
  have hgeom : (∑ i ∈ range (e + 1), p ^ i) * (p - 1) + 1 = p ^ (e + 1) := by
    induction e with
    | zero => simp; omega
    | succ k ih =>
      rw [sum_range_succ, add_mul, pow_succ p (k + 1)]
      have hsub : p ^ (k + 1) * (p - 1) + p ^ (k + 1) = p ^ (k + 1) * p := by
        rw [show p ^ (k + 1) * (p - 1) + p ^ (k + 1) = p ^ (k + 1) * ((p - 1) + 1) by ring,
          Nat.sub_add_cancel hp1]
      omega
  rwa [mul_comm]

private lemma mul_sigma_prime_pow_lt {p e : ℕ} (hp : p.Prime) :
    (p - 1) * σ 1 (p ^ e) < p * p ^ e := by
  have h := mul_sigma_prime_pow (e := e) hp
  rw [_root_.pow_succ'] at h
  omega

private lemma sigma_prime_pow_coprime {p e : ℕ} (hp : p.Prime) :
    (σ 1 (p ^ e)).Coprime p := by
  have h := mul_sigma_prime_pow (e := e) hp
  refine (hp.coprime_iff_not_dvd.mpr fun hd => ?_).symm
  have hd1 : p ∣ (p - 1) * σ 1 (p ^ e) := dvd_mul_of_dvd_right hd _
  have hd2 : p ∣ p ^ (e + 1) := dvd_pow_self p (by omega)
  have h1 : p ∣ 1 := (Nat.dvd_add_right hd1).mp (h ▸ hd2)
  exact hp.not_dvd_one h1

private lemma sigma_prime_pow_ge {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (p + 1) * p ^ e ≤ p * σ 1 (p ^ e) := by
  rw [sigma_one_apply, Nat.divisors_prime_pow hp, sum_map, Function.Embedding.coeFn_mk]
  have hsub : {e - 1, e} ⊆ range (e + 1) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    simp only [mem_range]
    omega
  have hne : e - 1 ≠ e := by omega
  have hsum : p ^ (e - 1) + p ^ e ≤ ∑ i ∈ range (e + 1), p ^ i := by
    have := sum_le_sum_of_subset (f := fun i => p ^ i) hsub
    rwa [sum_pair hne] at this
  have hmul : p * (p ^ (e - 1) + p ^ e) = (p + 1) * p ^ e := by
    have : p * p ^ (e - 1) = p ^ e := by
      conv_rhs => rw [show e = (e - 1) + 1 by omega, _root_.pow_succ']
    linarith
  exact hmul ▸ Nat.mul_le_mul_left p hsum

private lemma sigma_two_pow (a : ℕ) : σ 1 (2 ^ a) + 1 = 2 ^ (a + 1) := by
  simpa using mul_sigma_prime_pow (p := 2) (e := a) Nat.prime_two

private lemma sigma_two_pow_odd (a : ℕ) : Odd (σ 1 (2 ^ a)) := by
  have h := sigma_two_pow a
  refine Nat.odd_iff.mpr ?_
  have hev : 2 ∣ 2 ^ (a + 1) := dvd_pow_self 2 (by omega)
  omega

private lemma sigma_three_pow (b : ℕ) : 2 * σ 1 (3 ^ b) + 1 = 3 ^ (b + 1) := by
  simpa using mul_sigma_prime_pow (p := 3) (e := b) (by decide)

private lemma sigma_three_pow_odd_of_even {b : ℕ} (hb : Even b) : Odd (σ 1 (3 ^ b)) := by
  rw [sigma_one_apply, Nat.divisors_prime_pow (by decide : Nat.Prime 3), sum_map,
    Function.Embedding.coeFn_mk]
  rw [Nat.odd_iff, Finset.sum_nat_mod]
  have hmod : ∀ i : ℕ, 3 ^ i % 2 = 1 := by
    intro i
    induction i with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  rw [sum_congr rfl (fun i _ => hmod i), sum_const, card_range, smul_eq_mul, mul_one]
  obtain ⟨k, rfl⟩ := hb
  omega

private lemma sigma_prime_pow_mod_one {p c : ℕ} (hp : p.Prime) : σ 1 (p ^ c) % p = 1 := by
  rw [sigma_one_apply, Nat.divisors_prime_pow hp, sum_map, Function.Embedding.coeFn_mk]
  rw [sum_range_succ']
  simp only [pow_zero]
  have hdvd : p ∣ ∑ k ∈ range c, p ^ (k + 1) :=
    Finset.dvd_sum fun k _ => dvd_pow_self p (by omega)
  obtain ⟨m, hm⟩ := hdvd
  rw [hm, Nat.mul_add_mod, Nat.mod_eq_of_lt hp.one_lt]

/-- A divisor of `p^m * q^n` for distinct primes `p, q` has the form `p^i * q^j`. -/
private lemma eq_pow_mul_pow_of_dvd {d p q m n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hd : d ∣ p ^ m * q ^ n) : ∃ i j : ℕ, i ≤ m ∧ j ≤ n ∧ d = p ^ i * q ^ j := by
  have hd0 : d ≠ 0 := by
    intro h; subst h
    have h0 : p ^ m * q ^ n = 0 := zero_dvd_iff.mp hd
    have hpos : 0 < p ^ m * q ^ n := mul_pos (pow_pos hp.pos m) (pow_pos hq.pos n)
    omega
  have hle : d.factorization ≤ (p ^ m * q ^ n).factorization :=
    (Nat.factorization_le_iff_dvd hd0 (mul_ne_zero (pow_ne_zero m hp.ne_zero)
      (pow_ne_zero n hq.ne_zero))).mpr hd
  have hfac_pq : (p ^ m * q ^ n).factorization =
      Finsupp.single p m + Finsupp.single q n := by
    rw [Nat.factorization_mul (pow_ne_zero m hp.ne_zero) (pow_ne_zero n hq.ne_zero),
        hp.factorization_pow, hq.factorization_pow]
  refine ⟨d.factorization p, d.factorization q, ?_, ?_, ?_⟩
  · have h := hle p
    rw [hfac_pq] at h
    simpa [Finsupp.add_apply, Finsupp.single_apply, hpq.symm] using h
  · have h := hle q
    rw [hfac_pq] at h
    simpa [Finsupp.add_apply, Finsupp.single_apply, hpq] using h
  · have hsub : d.primeFactors ⊆ {p, q} := by
      intro r hr
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hrd : r ∣ p ^ m * q ^ n := (Nat.dvd_of_mem_primeFactors hr).trans hd
      rcases hrp.dvd_mul.mp hrd with h1 | h2
      · simp [(Nat.prime_dvd_prime_iff_eq hrp hp).mp (hrp.dvd_of_dvd_pow h1)]
      · simp [(Nat.prime_dvd_prime_iff_eq hrp hq).mp (hrp.dvd_of_dvd_pow h2)]
    have hself : d = ∏ r ∈ d.primeFactors, r ^ d.factorization r := by
      have h := (Nat.prod_factorization_pow_eq_self hd0).symm
      simpa only [Finsupp.prod, Nat.support_factorization] using h
    have hprod_eq : ∏ r ∈ d.primeFactors, r ^ d.factorization r =
        ∏ r ∈ ({p, q} : Finset ℕ), r ^ d.factorization r :=
      Finset.prod_subset hsub (fun r _ hrn => by
        have hr0 : d.factorization r = 0 :=
          Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        rw [hr0, pow_zero])
    rw [Finset.prod_pair hpq] at hprod_eq
    exact hself.trans hprod_eq

/-- Helper: `3^n = 2^m + 1` implies `n ≤ 2`. -/
private lemma three_pow_eq_two_pow_add_one {n m : ℕ} (h : 3 ^ n = 2 ^ m + 1) : n ≤ 2 := by
  by_cases hn : n ≤ 2
  · exact hn
  have hn3 : 3 ≤ n := by omega
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk2 : 2 ≤ k := by omega
    have hfac : (3 ^ k - 1) * (3 ^ k + 1) = 2 ^ m := by
      have h1 : 1 ≤ 3 ^ k := one_le_pow₀ (by norm_num)
      have hsq : 3 ^ n = 3 ^ k * 3 ^ k := by rw [hk, ← two_mul, mul_comm, pow_mul, sq]
      zify [h1]
      zify [h1] at h
      linarith
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨3 ^ k + 1, hfac.symm⟩
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      ⟨3 ^ k - 1, by rw [mul_comm]; exact hfac.symm⟩
    have h1 : 1 ≤ 3 ^ k := one_le_pow₀ (by norm_num)
    have hdiff : 2 ^ j = 2 ^ i + 2 := by omega
    have h9 : 9 ≤ 3 ^ k := by
      calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
    have hi3 : 3 ≤ i := by
      by_contra hi'
      have hi2 : i ≤ 2 := by omega
      interval_cases i <;> omega
    have hj_gt : i < j :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (by omega : 2 ^ i < 2 ^ j)
    have h4 : 4 ∣ 2 ^ i := (show (4 : ℕ) = 2 ^ 2 by norm_num) ▸ Nat.pow_dvd_pow 2 (by omega)
    have h4' : 4 ∣ 2 ^ j := (show (4 : ℕ) = 2 ^ 2 by norm_num) ▸ Nat.pow_dvd_pow 2 (by omega)
    have : 4 ∣ 2 := (Nat.dvd_add_right h4).mp (hdiff ▸ h4')
    omega
  · have hmod : ∀ j : ℕ, 3 ^ (2 * j + 1) % 4 = 3 := by
      intro j
      induction j with
      | zero => norm_num
      | succ l ih =>
        rw [show 2 * (l + 1) + 1 = 2 * l + 1 + 2 by ring, pow_add, Nat.mul_mod, ih]
        norm_num
    have h3 : 3 ^ n % 4 = 3 := hk ▸ hmod k
    have h2 : 2 ^ m % 4 = 2 := by omega
    have hm1 : m = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hm0 | hm2
      · interval_cases m; simp at h2
      · have : 4 ∣ 2 ^ m := (show (4 : ℕ) = 2 ^ 2 by norm_num) ▸ Nat.pow_dvd_pow 2 hm2
        omega
    subst hm1
    have : 27 ≤ 3 ^ n := (show (27 : ℕ) = 3 ^ 3 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hn3
    omega

/-- Helper: `3^x % 8` is either `1` or `3`. -/
private lemma three_pow_mod_eight (x : ℕ) : 3 ^ x % 8 = 1 ∨ 3 ^ x % 8 = 3 := by
  induction x with
  | zero => left; rfl
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> simp [h]

/-- Helper: `2^n = 3^x + 1` implies `n ≤ 2`. -/
private lemma two_pow_eq_three_pow_add_one {n x : ℕ} (h : 2 ^ n = 3 ^ x + 1) : n ≤ 2 := by
  by_contra hn
  have hn3 : 3 ≤ n := by omega
  have h8 : 8 ∣ 2 ^ n := (show (8 : ℕ) = 2 ^ 3 by norm_num) ▸ Nat.pow_dvd_pow 2 hn3
  have hmod := three_pow_mod_eight x
  omega

/-- Helper: `3^m + 1 = 2^r` implies `m ≤ 1`. -/
private lemma three_pow_add_one_eq_two_pow {m r : ℕ} (h : 3 ^ m + 1 = 2 ^ r) : m ≤ 1 := by
  by_contra hm
  have hm2 : 2 ≤ m := by omega
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hmod : ∀ j : ℕ, 3 ^ (j + j) % 4 = 1 := by
      intro j
      induction j with
      | zero => rfl
      | succ l ih =>
        rw [show (l + 1) + (l + 1) = (l + l) + 2 by ring, pow_add, Nat.mul_mod, ih]
        norm_num
    have h1 : 3 ^ m % 4 = 1 := hk ▸ hmod k
    have h2 : 2 ^ r % 4 = 2 := by omega
    have h9 : 9 ≤ 3 ^ m := (show (9 : ℕ) = 3 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hm2
    have hr2 : 2 ≤ r := by
      by_contra hr'
      have hr1 : r ≤ 1 := by omega
      interval_cases r <;> omega
    have : 4 ∣ 2 ^ r := (show (4 : ℕ) = 2 ^ 2 by norm_num) ▸ Nat.pow_dvd_pow 2 hr2
    omega
  · have hq : ∀ j : ℕ, ∃ q : ℕ, 3 ^ (2 * j + 1) + 1 = 4 * q ∧ q % 2 = 1 := by
      intro j
      induction j with
      | zero => exact ⟨1, by norm_num, by norm_num⟩
      | succ l ih =>
        obtain ⟨q, hql, hqo⟩ := ih
        refine ⟨9 * q - 2, ?_, ?_⟩
        · have : 3 ^ (2 * (l + 1) + 1) = 9 * 3 ^ (2 * l + 1) := by
            rw [show 2 * (l + 1) + 1 = 2 * l + 1 + 2 by ring, pow_add]
            norm_num; ring
          omega
        · omega
    obtain ⟨q, hqm, hqo⟩ := hq k
    rw [← hk] at hqm
    rw [hqm] at h
    have hdvd : q ∣ 2 ^ r := ⟨4, by linarith⟩
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    have hi0 : i = 0 := by
      by_contra hne
      have : 2 ∣ 2 ^ i := dvd_pow_self 2 hne
      omega
    subst hi0
    have hq1 : q = 1 := by simpa using hi
    subst hq1
    have : 27 ≤ 3 ^ m := (show (27 : ℕ) = 3 ^ 3 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- Case `b = 1`: `v = 2^a * 3 * t^c` with `σ 1 v = 3 * v`. -/
private lemma case_b_one {a c t : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (ht : t.Prime) (ht5 : 5 ≤ t)
    (heq : σ 1 (2 ^ a) * σ 1 (3 ^ 1) * σ 1 (t ^ c) = 2 ^ a * 3 ^ 2 * t ^ c) :
    2 ^ a * 3 ^ 1 * t ^ c = 120 ∨ 2 ^ a * 3 ^ 1 * t ^ c = 672 := by
  have hsig3 : σ 1 (3 ^ 1) = 4 := by decide +kernel
  rw [hsig3] at heq
  have ha2 : 2 ≤ a := by
    by_contra ha'
    have ha1 : a = 1 := by omega
    subst ha1
    have hsig2 : σ 1 (2 ^ 1) = 3 := by decide +kernel
    rw [hsig2] at heq
    have htc : 2 * σ 1 (t ^ c) = 3 * t ^ c := by linarith
    have hlt := mul_sigma_prime_pow_lt (e := c) ht
    have hbound : 3 * (t - 1) * t ^ c < 2 * t * t ^ c := by
      calc 3 * (t - 1) * t ^ c = (t - 1) * (3 * t ^ c) := by ring
        _ = (t - 1) * (2 * σ 1 (t ^ c)) := by rw [← htc]
        _ = 2 * ((t - 1) * σ 1 (t ^ c)) := by ring
        _ < 2 * (t * t ^ c) := Nat.mul_lt_mul_of_pos_left hlt (by norm_num)
        _ = 2 * t * t ^ c := by ring
    have : 3 * (t - 1) < 2 * t := lt_of_mul_lt_mul_right hbound (Nat.zero_le _)
    omega
  have hpow : 2 ^ a = 4 * 2 ^ (a - 2) := by
    conv_lhs => rw [show a = (a - 2) + 2 by omega, pow_add]
    norm_num; ring
  have hred : σ 1 (2 ^ a) * σ 1 (t ^ c) = 9 * 2 ^ (a - 2) * t ^ c := by
    apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 4)
    calc 4 * (σ 1 (2 ^ a) * σ 1 (t ^ c)) = σ 1 (2 ^ a) * 4 * σ 1 (t ^ c) := by ring
      _ = 2 ^ a * 3 ^ 2 * t ^ c := heq
      _ = 4 * 2 ^ (a - 2) * 3 ^ 2 * t ^ c := by rw [hpow]
      _ = 4 * (9 * 2 ^ (a - 2) * t ^ c) := by ring
  have htcop : (σ 1 (t ^ c)).Coprime (t ^ c) := (sigma_prime_pow_coprime ht).pow_right c
  have hdvd_tc : t ^ c ∣ σ 1 (2 ^ a) :=
    htcop.symm.dvd_of_dvd_mul_right ⟨9 * 2 ^ (a - 2), by rw [hred]; ring⟩
  obtain ⟨k, hk⟩ := hdvd_tc
  have hk_mul : k * σ 1 (t ^ c) = 9 * 2 ^ (a - 2) := by
    rw [hk] at hred
    have hpos : 0 < t ^ c := pow_pos ht.pos c
    apply Nat.mul_left_cancel hpos
    linarith
  have hk_odd : Odd k := by
    have hodd := sigma_two_pow_odd a
    rw [hk] at hodd
    exact hodd.of_dvd_nat (dvd_mul_left k _)
  have hk_cop2 : k.Coprime (2 ^ (a - 2)) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hk_odd.not_two_dvd_nat).symm.pow_right _
  have hk_dvd9 : k ∣ 9 := hk_cop2.dvd_of_dvd_mul_right ⟨σ 1 (t ^ c), by linarith⟩
  have hk_cases : k = 1 ∨ k = 3 ∨ k = 9 := by
    have hk_le : k ≤ 9 := Nat.le_of_dvd (by norm_num) hk_dvd9
    have hk_pos : 1 ≤ k := Nat.pos_of_dvd_of_pos hk_dvd9 (by norm_num)
    interval_cases k <;> omega
  have h2a1 : 2 ^ (a + 1) = 8 * 2 ^ (a - 2) := by
    rw [show a + 1 = (a - 2) + 3 by omega, pow_add]
    norm_num; ring
  have hs2 : k * t ^ c + 1 = 2 ^ (a + 1) := by
    have h := sigma_two_pow a
    rw [hk] at h
    linarith
  have hs_tc := mul_sigma_prime_pow (e := c) ht
  have hrel : 8 * k * σ 1 (t ^ c) = 9 * (k * t ^ c + 1) := by
    calc 8 * k * σ 1 (t ^ c) = 8 * (k * σ 1 (t ^ c)) := by ring
      _ = 8 * (9 * 2 ^ (a - 2)) := by rw [hk_mul]
      _ = 9 * (8 * 2 ^ (a - 2)) := by ring
      _ = 9 * 2 ^ (a + 1) := by rw [h2a1]
      _ = 9 * (k * t ^ c + 1) := by rw [hs2]
  have hrel' : 8 * k * ((t - 1) * σ 1 (t ^ c)) = 9 * (t - 1) * (k * t ^ c + 1) := by
    have := congrArg ((t - 1) * ·) hrel
    linarith
  have hmain : 8 * k * (t ^ (c + 1) - 1) = 9 * (t - 1) * (k * t ^ c + 1) := by
    have hs_sub : (t - 1) * σ 1 (t ^ c) = t ^ (c + 1) - 1 := by omega
    rwa [hs_sub] at hrel'
  rw [_root_.pow_succ'] at hmain
  have hpos_tc : 1 ≤ t ^ c := one_le_pow₀ ht.one_le
  have hpos_ttc : 1 ≤ t * t ^ c := Nat.mul_pos ht.pos (pow_pos ht.pos c)
  have ht_lt_of_bal : ∀ {rhs : ℕ}, 0 < rhs → (9 - t) * t ^ c = rhs → t < 9 := by
    intro rhs hr hb
    by_contra ht9
    have : 9 - t = 0 := by omega
    rw [this, zero_mul] at hb
    omega
  rcases hk_cases with rfl | rfl | rfl
  · exfalso
    have hbal_z : ((9 : ℤ) - t) * t ^ c = 9 * t - 1 := by
      zify [hpos_ttc, ht.one_le] at hmain; linarith
    have ht_lt : t < 9 := by
      by_contra ht9
      have : (9 : ℤ) - t ≤ 0 := by omega
      nlinarith
    have hbal : (9 - t) * t ^ c = 9 * t - 1 := by
      zify [ht_lt.le, (show 1 ≤ 9 * t by omega)]; exact hbal_z
    have ht_cases : t = 5 ∨ t = 7 := by
      interval_cases t <;> first
        | exact Or.inl rfl | exact Or.inr rfl | (exfalso; exact absurd ht (by decide))
    rcases ht_cases with rfl | rfl
    · have : 5 ∣ 11 := (show 5 ^ c = 11 by omega) ▸ dvd_pow_self 5 (by omega)
      omega
    · have : 7 ∣ 31 := (show 7 ^ c = 31 by omega) ▸ dvd_pow_self 7 (by omega)
      omega
  · have hbal_z : ((9 : ℤ) - t) * t ^ c = 3 * t + 5 := by
      zify [hpos_ttc, ht.one_le] at hmain; linarith
    have ht_lt : t < 9 := by
      by_contra ht9
      have : (9 : ℤ) - t ≤ 0 := by omega
      nlinarith
    have hbal : (9 - t) * t ^ c = 3 * t + 5 := by
      zify [ht_lt.le]; exact hbal_z
    have ht_cases : t = 5 ∨ t = 7 := by
      interval_cases t <;> first
        | exact Or.inl rfl | exact Or.inr rfl | (exfalso; exact absurd ht (by decide))
    rcases ht_cases with rfl | rfl
    · have hc_val : 5 ^ c = 5 := by omega
      have hc1 : c = 1 := by
        by_contra hne
        have : 25 ≤ 5 ^ c := (show (25 : ℕ) = 5 ^ 2 by norm_num) ▸
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      subst hc1
      have ha_val : 2 ^ (a + 1) = 16 := by omega
      have ha3 : a = 3 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · interval_cases a <;> norm_num at ha_val
        · have : 32 ≤ 2 ^ (a + 1) := (show (32 : ℕ) = 2 ^ 5 by norm_num) ▸
            Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
      subst ha3
      left; norm_num
    · exfalso
      have : 7 ∣ 13 := (show 7 ^ c = 13 by omega) ▸ dvd_pow_self 7 (by omega)
      omega
  · have hbal_z : ((9 : ℤ) - t) * t ^ c = t + 7 := by
      zify [hpos_ttc, ht.one_le] at hmain; linarith
    have ht_lt : t < 9 := by
      by_contra ht9
      have : (9 : ℤ) - t ≤ 0 := by omega
      nlinarith
    have hbal : (9 - t) * t ^ c = t + 7 := by
      zify [ht_lt.le]; exact hbal_z
    have ht_cases : t = 5 ∨ t = 7 := by
      interval_cases t <;> first
        | exact Or.inl rfl | exact Or.inr rfl | (exfalso; exact absurd ht (by decide))
    rcases ht_cases with rfl | rfl
    · exfalso
      have : 5 ∣ 3 := (show 5 ^ c = 3 by omega) ▸ dvd_pow_self 5 (by omega)
      omega
    · have hc_val : 7 ^ c = 7 := by omega
      have hc1 : c = 1 := by
        by_contra hne
        have : 49 ≤ 7 ^ c := (show (49 : ℕ) = 7 ^ 2 by norm_num) ▸
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      subst hc1
      have ha_val : 2 ^ (a + 1) = 64 := by omega
      have ha5 : a = 5 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · interval_cases a <;> norm_num at ha_val
        · have : 128 ≤ 2 ^ (a + 1) := (show (128 : ℕ) = 2 ^ 7 by norm_num) ▸
            Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
      subst ha5
      right; norm_num

/-- Helper for coprimality of `2^n - 1` and `2^n + 1`. -/
private lemma coprime_two_pow_sub_add (n : ℕ) (hn : 1 ≤ n) :
    (2 ^ n - 1).Coprime (2 ^ n + 1) := by
  apply Nat.coprime_of_dvd
  intro p hp hp1 hp2
  have h1 : 1 ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hp_dvd2 : p ∣ 2 := by
    have hsub : (2 ^ n + 1) - (2 ^ n - 1) = 2 := by omega
    rw [← hsub]
    exact Nat.dvd_sub hp2 hp1
  have hp2_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_dvd2
  subst hp2_eq
  have : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  omega

/-- Subcase: `b ≥ 2` even. -/
private lemma subcase_b_even {a b c t x y w : ℕ} (ha2 : 2 ≤ a) (hb : 2 ≤ b)
    (ht : t.Prime) (ht7 : 7 ≤ t) (hbe : Even b)
    (hx : x ≤ b + 1) (hy1 : 1 ≤ y) (hw1 : 1 ≤ w)
    (h2_fac : σ 1 (2 ^ a) = 3 ^ x * t ^ y)
    (h3_fac : σ 1 (3 ^ b) = t ^ w)
    (heq : σ 1 (2 ^ a) * σ 1 (3 ^ b) * σ 1 (t ^ c) = 2 ^ a * 3 ^ (b + 1) * t ^ c) :
    False := by
  have ht_ne3 : 3 ≠ t := by omega
  have h3sub : 3 ^ (b + 1) = 3 ^ x * 3 ^ (b + 1 - x) := by
    rw [← pow_add, Nat.add_sub_cancel' hx]
  have htc_eq : σ 1 (t ^ c) * t ^ (y + w) = 2 ^ a * 3 ^ (b + 1 - x) * t ^ c := by
    rw [h2_fac, h3_fac, h3sub] at heq
    have hpos : 0 < 3 ^ x := pow_pos (by norm_num) x
    apply Nat.mul_left_cancel hpos
    calc 3 ^ x * (σ 1 (t ^ c) * t ^ (y + w))
        = 3 ^ x * t ^ y * t ^ w * σ 1 (t ^ c) := by rw [pow_add]; ring
      _ = 2 ^ a * (3 ^ x * 3 ^ (b + 1 - x)) * t ^ c := heq
      _ = 3 ^ x * (2 ^ a * 3 ^ (b + 1 - x) * t ^ c) := by ring
  have hyw_le : y + w ≤ c := by
    have ht_ne2 : 2 ≠ t := by omega
    have hcop_23 : (t ^ (y + w)).Coprime (2 ^ a * 3 ^ (b + 1 - x)) :=
      Nat.Coprime.mul_right
        (((Nat.coprime_primes ht Nat.prime_two).mpr ht_ne2.symm).pow _ _)
        (((Nat.coprime_primes ht (by decide)).mpr ht_ne3.symm).pow _ _)
    have hdvd : t ^ (y + w) ∣ t ^ c :=
      hcop_23.dvd_of_dvd_mul_left ⟨σ 1 (t ^ c), by
        calc 2 ^ a * 3 ^ (b + 1 - x) * t ^ c = σ 1 (t ^ c) * t ^ (y + w) := htc_eq.symm
          _ = t ^ (y + w) * σ 1 (t ^ c) := mul_comm _ _⟩
    exact (Nat.pow_dvd_pow_iff_le_right ht.one_lt).mp hdvd
  have htsub : t ^ c = t ^ (y + w) * t ^ (c - (y + w)) := by
    rw [← pow_add, Nat.add_sub_cancel' hyw_le]
  have hsig_tc_eq : σ 1 (t ^ c) = 2 ^ a * 3 ^ (b + 1 - x) * t ^ (c - (y + w)) := by
    have hpos : 0 < t ^ (y + w) := pow_pos ht.pos (y + w)
    apply Nat.mul_right_cancel hpos
    calc σ 1 (t ^ c) * t ^ (y + w) = 2 ^ a * 3 ^ (b + 1 - x) * t ^ c := htc_eq
      _ = 2 ^ a * 3 ^ (b + 1 - x) * (t ^ (y + w) * t ^ (c - (y + w))) := by rw [htsub]
      _ = 2 ^ a * 3 ^ (b + 1 - x) * t ^ (c - (y + w)) * t ^ (y + w) := by ring
  have hc_eq : c = y + w := by
    by_contra hne
    have htd : t ∣ σ 1 (t ^ c) := by
      rw [hsig_tc_eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self t (by omega)) _
    exact (ht.coprime_iff_not_dvd.mp (sigma_prime_pow_coprime ht).symm) htd
  have hsig_tc : σ 1 (t ^ c) = 2 ^ a * 3 ^ (b + 1 - x) := by
    rw [hsig_tc_eq, hc_eq, Nat.sub_self, pow_zero, mul_one]
  -- Mod t: 2 * 3^x ≡ 1 (mod t)
  have h2_mod : 2 ^ (a + 1) % t = 1 := by
    have hs := sigma_two_pow a
    rw [h2_fac] at hs
    obtain ⟨q, hq⟩ := dvd_pow_self t (show y ≠ 0 by omega)
    rw [hq] at hs
    have hmul : 2 ^ (a + 1) = t * (3 ^ x * q) + 1 := by linarith
    rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt ht.one_lt]
  have h3_mod : 3 ^ (b + 1) % t = 1 := by
    have hs := sigma_three_pow b
    rw [h3_fac] at hs
    obtain ⟨q, hq⟩ := dvd_pow_self t (show w ≠ 0 by omega)
    rw [hq] at hs
    have hmul : 3 ^ (b + 1) = t * (2 * q) + 1 := by linarith
    rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt ht.one_lt]
  have htc_mod : (2 ^ a * 3 ^ (b + 1 - x)) % t = 1 := by
    rw [← hsig_tc]; exact sigma_prime_pow_mod_one ht
  have h23x_mod : (2 * 3 ^ x) % t = 1 := by
    have hprod_mod : (2 * 3 ^ x * (2 ^ a * 3 ^ (b + 1 - x))) % t = (2 * 3 ^ x) % t := by
      rw [Nat.mul_mod, htc_mod, mul_one, Nat.mod_mod]
    have hrearr : 2 * 3 ^ x * (2 ^ a * 3 ^ (b + 1 - x)) = 2 ^ (a + 1) * 3 ^ (b + 1) := by
      calc 2 * 3 ^ x * (2 ^ a * 3 ^ (b + 1 - x))
          = (2 * 2 ^ a) * (3 ^ x * 3 ^ (b + 1 - x)) := by ring
        _ = 2 ^ (a + 1) * 3 ^ (b + 1) := by rw [← _root_.pow_succ' 2 a, ← h3sub]
    rw [hrearr, Nat.mul_mod, h2_mod, h3_mod, mul_one, Nat.mod_eq_of_lt ht.one_lt] at hprod_mod
    exact hprod_mod.symm
  have hx1 : 1 ≤ x := by
    by_contra hx0
    have hxz : x = 0 := by omega
    subst hxz
    simp only [pow_zero, mul_one] at h23x_mod
    rw [Nat.mod_eq_of_lt (by omega : 2 < t)] at h23x_mod
    omega
  -- 3 ∣ 2^(a+1) - 1, so a + 1 is even
  have h3_dvd : 3 ∣ 2 ^ (a + 1) - 1 := by
    have hs := sigma_two_pow a
    rw [show 2 ^ (a + 1) - 1 = σ 1 (2 ^ a) by omega, h2_fac]
    exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
  have ha_even : Even (a + 1) := by
    by_contra hnot
    obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hnot
    have hmod : ∀ l : ℕ, 2 ^ (2 * l + 1) % 3 = 2 := by
      intro l
      induction l with
      | zero => norm_num
      | succ s ih =>
        rw [show 2 * (s + 1) + 1 = 2 * s + 1 + 2 by ring, pow_add, Nat.mul_mod, ih]
        norm_num
    have h2 : 2 ^ (a + 1) % 3 = 2 := hj ▸ hmod j
    have hge : 1 ≤ 2 ^ (a + 1) := one_le_pow₀ (by norm_num)
    omega
  obtain ⟨n, hn⟩ := ha_even
  have hn2 : 2 ≤ n := by omega
  have h1n : 1 ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hfac : (2 ^ n - 1) * (2 ^ n + 1) = 3 ^ x * t ^ y := by
    have hsq : 2 ^ (a + 1) = 2 ^ n * 2 ^ n := by rw [hn, ← two_mul, mul_comm, pow_mul, sq]
    have hs := sigma_two_pow a
    rw [h2_fac] at hs
    zify [h1n]
    zify at hs hsq
    linarith
  have hcop_pm := coprime_two_pow_sub_add n (by omega)
  have h3_or : 3 ∣ 2 ^ n - 1 ∨ 3 ∣ 2 ^ n + 1 :=
    (by decide : Nat.Prime 3).dvd_mul.mp (hfac ▸ dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _)
  have ht_or : t ∣ 2 ^ n - 1 ∨ t ∣ 2 ^ n + 1 :=
    ht.dvd_mul.mp (hfac ▸ dvd_mul_of_dvd_right (dvd_pow_self t (by omega)) _)
  have hpos_xy : 0 < 3 ^ x * t ^ y := mul_pos (pow_pos (by norm_num) x) (pow_pos ht.pos y)
  have h4n : 4 ≤ 2 ^ n := (show (4 : ℕ) = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hn2
  rcases h3_or with h3m | h3p
  · have h3_not_p : ¬ 3 ∣ 2 ^ n + 1 := fun h => by
      have : 3 ∣ Nat.gcd (2 ^ n - 1) (2 ^ n + 1) := Nat.dvd_gcd h3m h
      rw [hcop_pm.gcd_eq_one] at this; omega
    have h3x_dvd : 3 ^ x ∣ 2 ^ n - 1 :=
      (((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3_not_p).pow_left x).dvd_of_dvd_mul_right
        ⟨t ^ y, hfac⟩
    rcases ht_or with htm | htp
    · have ht_not_p : ¬ t ∣ 2 ^ n + 1 := fun h => by
        have : t ∣ Nat.gcd (2 ^ n - 1) (2 ^ n + 1) := Nat.dvd_gcd htm h
        rw [hcop_pm.gcd_eq_one] at this; exact ht.not_dvd_one this
      have hty_dvd : t ^ y ∣ 2 ^ n - 1 :=
        ((ht.coprime_iff_not_dvd.mpr ht_not_p).pow_left y).dvd_of_dvd_mul_right
          ⟨3 ^ x, by rw [hfac, mul_comm]⟩
      have hfull : 3 ^ x * t ^ y ∣ 2 ^ n - 1 :=
        (((Nat.coprime_primes (by decide) ht).mpr ht_ne3).pow x y).mul_dvd_of_dvd_of_dvd h3x_dvd hty_dvd
      have hle := Nat.le_of_dvd (by omega) hfull
      have : (2 ^ n - 1) * (2 ^ n + 1) ≤ 2 ^ n - 1 := hfac.symm ▸ hle
      nlinarith
    · have ht_not_m : ¬ t ∣ 2 ^ n - 1 := fun h => by
        have : t ∣ Nat.gcd (2 ^ n - 1) (2 ^ n + 1) := Nat.dvd_gcd h htp
        rw [hcop_pm.gcd_eq_one] at this; exact ht.not_dvd_one this
      have hty_dvd : t ^ y ∣ 2 ^ n + 1 :=
        ((ht.coprime_iff_not_dvd.mpr ht_not_m).pow_left y).dvd_of_dvd_mul_left
          ⟨3 ^ x, by rw [hfac, mul_comm]⟩
      obtain ⟨q1, hq1⟩ := h3x_dvd
      obtain ⟨q2, hq2⟩ := hty_dvd
      have hq12 : q1 * q2 = 1 := by
        apply Nat.mul_left_cancel hpos_xy
        calc 3 ^ x * t ^ y * (q1 * q2) = (3 ^ x * q1) * (t ^ y * q2) := by ring
          _ = (2 ^ n - 1) * (2 ^ n + 1) := by rw [← hq1, ← hq2]
          _ = 3 ^ x * t ^ y * 1 := by rw [hfac, mul_one]
      have hq1_eq : q1 = 1 := Nat.eq_one_of_mul_eq_one_right hq12
      have hq2_eq : q2 = 1 := Nat.eq_one_of_mul_eq_one_left hq12
      rw [hq1_eq, mul_one] at hq1
      rw [hq2_eq, mul_one] at hq2
      have hn_le : n ≤ 2 := two_pow_eq_three_pow_add_one (x := x) (by omega)
      have hn_eq : n = 2 := by omega
      subst hn_eq
      have : t ∣ 5 := (show t ^ y = 5 by omega) ▸ dvd_pow_self t (by omega)
      have := Nat.le_of_dvd (by norm_num) this
      omega
  · have h3_not_m : ¬ 3 ∣ 2 ^ n - 1 := fun h => by
      have : 3 ∣ Nat.gcd (2 ^ n - 1) (2 ^ n + 1) := Nat.dvd_gcd h h3p
      rw [hcop_pm.gcd_eq_one] at this; omega
    have h3x_dvd : 3 ^ x ∣ 2 ^ n + 1 :=
      (((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3_not_m).pow_left x).dvd_of_dvd_mul_left
        ⟨t ^ y, by rw [← hfac]⟩
    rcases ht_or with htm | htp
    · have ht_not_p : ¬ t ∣ 2 ^ n + 1 := fun h => by
        have : t ∣ Nat.gcd (2 ^ n - 1) (2 ^ n + 1) := Nat.dvd_gcd htm h
        rw [hcop_pm.gcd_eq_one] at this; exact ht.not_dvd_one this
      have hty_dvd : t ^ y ∣ 2 ^ n - 1 :=
        ((ht.coprime_iff_not_dvd.mpr ht_not_p).pow_left y).dvd_of_dvd_mul_right
          ⟨3 ^ x, by rw [hfac, mul_comm]⟩
      obtain ⟨q1, hq1⟩ := h3x_dvd
      obtain ⟨q2, hq2⟩ := hty_dvd
      have hq12 : q1 * q2 = 1 := by
        apply Nat.mul_left_cancel hpos_xy
        calc 3 ^ x * t ^ y * (q1 * q2) = (t ^ y * q2) * (3 ^ x * q1) := by ring
          _ = (2 ^ n - 1) * (2 ^ n + 1) := by rw [← hq1, ← hq2]
          _ = 3 ^ x * t ^ y * 1 := by rw [hfac, mul_one]
      have hq1_eq : q1 = 1 := Nat.eq_one_of_mul_eq_one_right hq12
      have hq2_eq : q2 = 1 := Nat.eq_one_of_mul_eq_one_left hq12
      rw [hq1_eq, mul_one] at hq1
      rw [hq2_eq, mul_one] at hq2
      have hx_le : x ≤ 2 := three_pow_eq_two_pow_add_one hq1.symm
      have hx_eq : x = 2 := by interval_cases x <;> omega
      subst hx_eq
      have hn_eq : n = 3 := by
        have h8 : 2 ^ n = 8 := by omega
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · interval_cases n <;> norm_num at h8
        · have : 16 ≤ 2 ^ n := (show (16 : ℕ) = 2 ^ 4 by norm_num) ▸
            Nat.pow_le_pow_right (by norm_num) hgt
          omega
      subst hn_eq
      have ht_eq : t = 7 := by
        have hd : t ∣ 7 := (show t ^ y = 7 by omega) ▸ dvd_pow_self t (by omega)
        exact (Nat.prime_dvd_prime_iff_eq ht (by decide)).mp hd
      subst ht_eq
      obtain ⟨j, hj⟩ := hbe
      have hmod7 : ∀ e : ℕ, 3 ^ (2 * e + 1) % 7 = 3 ∨
          3 ^ (2 * e + 1) % 7 = 5 ∨ 3 ^ (2 * e + 1) % 7 = 6 := by
        intro e
        induction e with
        | zero => left; norm_num
        | succ l ih =>
          rw [show 2 * (l + 1) + 1 = 2 * l + 1 + 2 by ring, pow_add, Nat.mul_mod]
          rcases ih with h | h | h <;> simp [h]
      have hbad := hmod7 j
      rw [show 2 * j + 1 = b + 1 by omega] at hbad
      omega
    · have ht_not_m : ¬ t ∣ 2 ^ n - 1 := fun h => by
        have : t ∣ Nat.gcd (2 ^ n - 1) (2 ^ n + 1) := Nat.dvd_gcd h htp
        rw [hcop_pm.gcd_eq_one] at this; exact ht.not_dvd_one this
      have hty_dvd : t ^ y ∣ 2 ^ n + 1 :=
        ((ht.coprime_iff_not_dvd.mpr ht_not_m).pow_left y).dvd_of_dvd_mul_left
          ⟨3 ^ x, by rw [hfac, mul_comm]⟩
      have hfull : 3 ^ x * t ^ y ∣ 2 ^ n + 1 :=
        (((Nat.coprime_primes (by decide) ht).mpr ht_ne3).pow x y).mul_dvd_of_dvd_of_dvd h3x_dvd hty_dvd
      have hle := Nat.le_of_dvd (by positivity) hfull
      have hle' : (2 ^ n - 1) * (2 ^ n + 1) ≤ 2 ^ n + 1 := hfac.symm ▸ hle
      have hge2 : 2 ≤ 2 ^ n - 1 := by omega
      nlinarith

/-- Subcase: `b ≥ 3` odd. -/
private lemma subcase_b_odd {b t u w : ℕ} (hb : 2 ≤ b) (ht : t.Prime) (ht7 : 7 ≤ t)
    (hbo : Odd b) (hw1 : 1 ≤ w) (h3_fac : σ 1 (3 ^ b) = 2 ^ u * t ^ w) : False := by
  obtain ⟨k, hk⟩ := hbo
  let m := k + 1
  have hm2 : 2 ≤ m := by omega
  have hbp1 : b + 1 = 2 * m := by omega
  have h1 : 1 ≤ 3 ^ m := one_le_pow₀ (by norm_num)
  have hfac : (3 ^ m - 1) * (3 ^ m + 1) = 2 ^ (u + 1) * t ^ w := by
    have hsq : 3 ^ (b + 1) = 3 ^ m * 3 ^ m := by rw [hbp1, mul_comm, pow_mul, sq]
    have hs := sigma_three_pow b
    rw [h3_fac] at hs
    rw [_root_.pow_succ' 2 u]
    zify [h1]
    zify at hs hsq
    linarith
  have ht_or : t ∣ 3 ^ m - 1 ∨ t ∣ 3 ^ m + 1 :=
    ht.dvd_mul.mp (hfac ▸ dvd_mul_of_dvd_right (dvd_pow_self t (by omega)) _)
  have hpos_tw : 0 < t ^ w := pow_pos ht.pos w
  rcases ht_or with htm | htp
  · have ht_not_p : ¬ t ∣ 3 ^ m + 1 := fun h => by
      have : t ∣ 2 := by
        rw [show 2 = (3 ^ m + 1) - (3 ^ m - 1) by omega]
        exact Nat.dvd_sub h htm
      have := Nat.le_of_dvd (by norm_num) this
      omega
    have hty_dvd : t ^ w ∣ 3 ^ m - 1 :=
      ((ht.coprime_iff_not_dvd.mpr ht_not_p).pow_left w).dvd_of_dvd_mul_right
        ⟨2 ^ (u + 1), by rw [hfac, mul_comm]⟩
    obtain ⟨q, hq⟩ := hty_dvd
    have hdvd_p : 3 ^ m + 1 ∣ 2 ^ (u + 1) := by
      refine ⟨q, ?_⟩
      apply Nat.mul_left_cancel hpos_tw
      calc t ^ w * 2 ^ (u + 1) = 2 ^ (u + 1) * t ^ w := by ring
        _ = (3 ^ m - 1) * (3 ^ m + 1) := hfac.symm
        _ = t ^ w * ((3 ^ m + 1) * q) := by rw [hq]; ring
    obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_p
    have := three_pow_add_one_eq_two_pow hr
    omega
  · have ht_not_m : ¬ t ∣ 3 ^ m - 1 := fun h => by
      have : t ∣ 2 := by
        rw [show 2 = (3 ^ m + 1) - (3 ^ m - 1) by omega]
        exact Nat.dvd_sub htp h
      have := Nat.le_of_dvd (by norm_num) this
      omega
    have hty_dvd : t ^ w ∣ 3 ^ m + 1 :=
      ((ht.coprime_iff_not_dvd.mpr ht_not_m).pow_left w).dvd_of_dvd_mul_left
        ⟨2 ^ (u + 1), by rw [hfac, mul_comm]⟩
    obtain ⟨q, hq⟩ := hty_dvd
    have hdvd_m : 3 ^ m - 1 ∣ 2 ^ (u + 1) := by
      refine ⟨q, ?_⟩
      apply Nat.mul_left_cancel hpos_tw
      calc t ^ w * 2 ^ (u + 1) = 2 ^ (u + 1) * t ^ w := by ring
        _ = (3 ^ m - 1) * (3 ^ m + 1) := hfac.symm
        _ = t ^ w * ((3 ^ m - 1) * q) := by rw [hq]; ring
    obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_m
    have hm_le : m ≤ 2 := three_pow_eq_two_pow_add_one (m := r) (by omega)
    have hb_eq : b = 3 := by omega
    subst hb_eq
    have hsig40 : σ 1 (3 ^ 3) = 40 := by decide +kernel
    rw [hsig40] at h3_fac
    have ht_dvd40 : t ∣ 40 := h3_fac ▸ dvd_mul_of_dvd_right (dvd_pow_self t (by omega)) _
    have hcop8 : t.Coprime 8 :=
      (ht.coprime_iff_not_dvd.mpr (fun h : t ∣ 2 => by
        have := Nat.le_of_dvd (by norm_num) h; omega)).pow_right 3
    have h5 : t ∣ 5 := hcop8.dvd_of_dvd_mul_left (by norm_num; exact ht_dvd40)
    have := Nat.le_of_dvd (by norm_num) h5
    omega

/-- Case `b ≥ 2` is impossible. -/
private lemma case_b_ge_two {a b c t : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) (hc : 1 ≤ c)
    (ht : t.Prime) (ht5 : 5 ≤ t)
    (heq : σ 1 (2 ^ a) * σ 1 (3 ^ b) * σ 1 (t ^ c) = 2 ^ a * 3 ^ (b + 1) * t ^ c) :
    False := by
  have ha2 : 2 ≤ a := by
    by_contra ha'
    have ha1 : a = 1 := by omega
    subst ha1
    have hsig2 : σ 1 (2 ^ 1) = 3 := by decide +kernel
    rw [hsig2] at heq
    have hred : σ 1 (3 ^ b) * σ 1 (t ^ c) = 2 * 3 ^ b * t ^ c := by
      rw [pow_succ 3 b] at heq; linarith
    have h3 : 2 * σ 1 (3 ^ b) < 3 * 3 ^ b := by
      simpa using mul_sigma_prime_pow_lt (p := 3) (e := b) (by decide)
    have ht' := mul_sigma_prime_pow_lt (p := t) (e := c) ht
    have hmul : 2 * (t - 1) * (σ 1 (3 ^ b) * σ 1 (t ^ c)) < 3 * t * (3 ^ b * t ^ c) := by
      calc 2 * (t - 1) * (σ 1 (3 ^ b) * σ 1 (t ^ c))
          = (2 * σ 1 (3 ^ b)) * ((t - 1) * σ 1 (t ^ c)) := by ring
        _ < (3 * 3 ^ b) * (t * t ^ c) := Nat.mul_lt_mul_of_lt_of_lt h3 ht'
        _ = 3 * t * (3 ^ b * t ^ c) := by ring
    rw [hred] at hmul
    have hpos : 0 < 3 ^ b * t ^ c := mul_pos (pow_pos (by norm_num) b) (pow_pos ht.pos c)
    have hcancel : 4 * (t - 1) < 3 * t := by nlinarith
    omega
  have ht7 : 7 ≤ t := by
    by_contra ht'
    have ht_eq : t = 5 := by
      interval_cases t <;> first | rfl | (exfalso; exact absurd ht (by decide))
    subst ht_eq
    have h2 : 7 * 2 ^ a ≤ 4 * σ 1 (2 ^ a) := by
      have hs := sigma_two_pow a
      have hge : 4 ≤ 2 ^ a := (show (4 : ℕ) = 2 ^ 2 by norm_num) ▸
        Nat.pow_le_pow_right (by norm_num) ha2
      omega
    have h3 : 13 * 3 ^ b ≤ 9 * σ 1 (3 ^ b) := by
      have hs := sigma_three_pow b
      have hge : 9 ≤ 3 ^ b := (show (9 : ℕ) = 3 ^ 2 by norm_num) ▸
        Nat.pow_le_pow_right (by norm_num) hb
      omega
    have h5 : 6 * 5 ^ c ≤ 5 * σ 1 (5 ^ c) := by
      simpa using sigma_prime_pow_ge (p := 5) (e := c) (by decide) hc
    have hprod : 7 * 13 * 6 * (2 ^ a * 3 ^ b * 5 ^ c) ≤
        4 * 9 * 5 * (σ 1 (2 ^ a) * σ 1 (3 ^ b) * σ 1 (5 ^ c)) := by
      calc 7 * 13 * 6 * (2 ^ a * 3 ^ b * 5 ^ c)
          = (7 * 2 ^ a) * (13 * 3 ^ b) * (6 * 5 ^ c) := by ring
        _ ≤ (4 * σ 1 (2 ^ a)) * (9 * σ 1 (3 ^ b)) * (5 * σ 1 (5 ^ c)) :=
            Nat.mul_le_mul (Nat.mul_le_mul h2 h3) h5
        _ = 4 * 9 * 5 * (σ 1 (2 ^ a) * σ 1 (3 ^ b) * σ 1 (5 ^ c)) := by ring
    rw [heq, pow_succ 3 b] at hprod
    have hpos : 0 < 2 ^ a * 3 ^ b * 5 ^ c := by positivity
    nlinarith
  have hdvd2 : σ 1 (2 ^ a) ∣ 3 ^ (b + 1) * t ^ c := by
    have hcop : (σ 1 (2 ^ a)).Coprime (2 ^ a) := (sigma_prime_pow_coprime Nat.prime_two).pow_right a
    exact hcop.dvd_of_dvd_mul_left ⟨σ 1 (3 ^ b) * σ 1 (t ^ c), by linarith⟩
  have hdvd3 : σ 1 (3 ^ b) ∣ 2 ^ a * t ^ c := by
    have hcop : (σ 1 (3 ^ b)).Coprime (3 ^ (b + 1)) :=
      (sigma_prime_pow_coprime (by decide : Nat.Prime 3)).pow_right (b + 1)
    exact hcop.dvd_of_dvd_mul_left ⟨σ 1 (2 ^ a) * σ 1 (t ^ c), by linarith⟩
  obtain ⟨x, y, hx, _, h2_fac⟩ := eq_pow_mul_pow_of_dvd (by decide) ht (by omega) hdvd2
  obtain ⟨u, w, _, _, h3_fac⟩ := eq_pow_mul_pow_of_dvd Nat.prime_two ht (by omega) hdvd3
  have hy1 : 1 ≤ y := by
    by_contra hy0
    have hyz : y = 0 := by omega
    subst hyz
    rw [pow_zero, mul_one] at h2_fac
    have hs := sigma_two_pow a
    rw [h2_fac] at hs
    have := two_pow_eq_three_pow_add_one hs.symm
    omega
  have hw1 : 1 ≤ w := by
    by_contra hw0
    have hwz : w = 0 := by omega
    subst hwz
    rw [pow_zero, mul_one] at h3_fac
    have hs := sigma_three_pow b
    rw [h3_fac, ← _root_.pow_succ' 2 u] at hs
    have := three_pow_eq_two_pow_add_one hs.symm
    omega
  rcases Nat.even_or_odd b with hbe | hbo
  · have hodd3 : Odd (σ 1 (3 ^ b)) := sigma_three_pow_odd_of_even hbe
    have hu0 : u = 0 := by
      by_contra hne
      have : 2 ∣ σ 1 (3 ^ b) := by
        rw [h3_fac]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 hne) _
      exact hodd3.not_two_dvd_nat this
    subst hu0
    rw [pow_zero, one_mul] at h3_fac
    exact subcase_b_even ha2 hb ht ht7 hbe hx hy1 hw1 h2_fac h3_fac heq
  · exact subcase_b_odd hb ht ht7 hbo hw1 h3_fac

/-- Helper: extract 3 strictly ordered elements from a `Finset ℕ` of card 3. -/
private lemma card_three_ordered {S : Finset ℕ} (hcard : S.card = 3) :
    ∃ p q t : ℕ, p < q ∧ q < t ∧ S = {p, q, t} := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  rcases lt_or_gt_of_ne hab with h1 | h1 <;>
  rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
  rcases lt_or_gt_of_ne hac with h3 | h3
  · exact ⟨a, b, c, h1, h2, rfl⟩
  · omega
  · exact ⟨a, c, b, h3, h2, by ext x; simp; tauto⟩
  · exact ⟨c, a, b, h3, h1, by ext x; simp; tauto⟩
  · exact ⟨b, a, c, h1, h3, by ext x; simp; tauto⟩
  · exact ⟨b, c, a, h2, h3, by ext x; simp; tauto⟩
  · omega
  · exact ⟨c, b, a, h2, h1, by ext x; simp; tauto⟩

end OMA.P_integral_abundancy_quotient_consecutive_integers_R1_H2

theorem OMA.solution :
    OMA.R_integral_abundancy_quotient_consecutive_integers_R1.H2 := by
  intro v r hv hr hcard hsig
  open OMA.P_integral_abundancy_quotient_consecutive_integers_R1_H2 in
  have hcard_pos : 0 < v.primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  -- Helper: factorization of v for prime factor decomposition
  have hpos_v : 0 < v := by omega
  have hv_ne0 : v ≠ 0 := by omega
  -- Case split on v.primeFactors.card ∈ {1, 2, 3}
  have h123 : v.primeFactors.card = 1 ∨ v.primeFactors.card = 2 ∨ v.primeFactors.card = 3 := by
    omega
  rcases h123 with hc1 | hc2 | hc3
  · exfalso
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
    have hmem_p : p ∈ v.primeFactors := hp ▸ Finset.mem_singleton_self p
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hmem_p
    have hv_eq : v = p ^ v.factorization p := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hv_ne0]
      simp only [Finsupp.prod, Nat.support_factorization, hp, Finset.prod_singleton]
    have hlt := mul_sigma_prime_pow_lt (e := v.factorization p) hpp
    rw [← hv_eq, hsig] at hlt
    have hp2 : 2 ≤ p := hpp.two_le
    have h1 : r * (p - 1) < p := by nlinarith
    have h2 : 3 * (p - 1) ≤ r * (p - 1) := Nat.mul_le_mul_right _ hr
    omega
  · exfalso
    obtain ⟨p, q, hpq, hpqs⟩ := Finset.card_eq_two.mp hc2
    have hmem_p : p ∈ v.primeFactors := by rw [hpqs]; simp
    have hmem_q : q ∈ v.primeFactors := by rw [hpqs]; simp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hmem_p
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hmem_q
    have hv_eq : v = p ^ v.factorization p * q ^ v.factorization q := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hv_ne0]
      simp only [Finsupp.prod, Nat.support_factorization, hpqs, Finset.prod_pair hpq]
    have hcop : (p ^ v.factorization p).Coprime (q ^ v.factorization q) :=
      ((Nat.coprime_primes hpp hqp).mpr hpq).pow _ _
    have hsig_m : ArithmeticFunction.sigma 1 v =
        ArithmeticFunction.sigma 1 (p ^ v.factorization p) *
        ArithmeticFunction.sigma 1 (q ^ v.factorization q) := by
      conv_lhs => rw [hv_eq]
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
    have h1 := mul_sigma_prime_pow_lt (e := v.factorization p) hpp
    have h2 := mul_sigma_prime_pow_lt (e := v.factorization q) hqp
    have hprod : (p - 1) * (q - 1) * ArithmeticFunction.sigma 1 v < p * q * v := by
      calc (p - 1) * (q - 1) * ArithmeticFunction.sigma 1 v
          = ((p - 1) * ArithmeticFunction.sigma 1 (p ^ v.factorization p)) *
            ((q - 1) * ArithmeticFunction.sigma 1 (q ^ v.factorization q)) := by
              rw [hsig_m]; ring
        _ < (p * p ^ v.factorization p) * (q * q ^ v.factorization q) :=
              Nat.mul_lt_mul_of_lt_of_lt h1 h2
        _ = p * q * (p ^ v.factorization p * q ^ v.factorization q) := by ring
        _ = p * q * v := by rw [← hv_eq]
    rw [hsig] at hprod
    have hcancel : r * (p - 1) * (q - 1) < p * q := by nlinarith
    have hp2 : 2 ≤ p := hpp.two_le
    have hq2 : 2 ≤ q := hqp.two_le
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · have hp' : p ≤ 2 * (p - 1) := by omega
      have hq' : 2 * q ≤ 3 * (q - 1) := by omega
      have hmul' : 2 * (p * q) ≤ 6 * ((p - 1) * (q - 1)) := by
        calc 2 * (p * q) = p * (2 * q) := by ring
          _ ≤ (2 * (p - 1)) * (3 * (q - 1)) := Nat.mul_le_mul hp' hq'
          _ = 6 * ((p - 1) * (q - 1)) := by ring
      have h3le : 3 * ((p - 1) * (q - 1)) ≤ r * (p - 1) * (q - 1) := by
        have := Nat.mul_le_mul_right ((p - 1) * (q - 1)) hr
        linarith
      linarith
    · have hq' : q ≤ 2 * (q - 1) := by omega
      have hp' : 2 * p ≤ 3 * (p - 1) := by omega
      have hmul' : 2 * (p * q) ≤ 6 * ((p - 1) * (q - 1)) := by
        calc 2 * (p * q) = (2 * p) * q := by ring
          _ ≤ (3 * (p - 1)) * (2 * (q - 1)) := Nat.mul_le_mul hp' hq'
          _ = 6 * ((p - 1) * (q - 1)) := by ring
      have h3le : 3 * ((p - 1) * (q - 1)) ≤ r * (p - 1) * (q - 1) := by
        have := Nat.mul_le_mul_right ((p - 1) * (q - 1)) hr
        linarith
      linarith
  · obtain ⟨p, q, t, hpq, hqt, hS⟩ := card_three_ordered hc3
    have hpt : p < t := lt_trans hpq hqt
    have hmem_p : p ∈ v.primeFactors := by rw [hS]; simp
    have hmem_q : q ∈ v.primeFactors := by rw [hS]; simp
    have hmem_t : t ∈ v.primeFactors := by rw [hS]; simp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hmem_p
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hmem_q
    have htp : t.Prime := Nat.prime_of_mem_primeFactors hmem_t
    set a := v.factorization p
    set b := v.factorization q
    set c := v.factorization t
    have hv_eq : v = p ^ a * q ^ b * t ^ c := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hv_ne0]
      simp only [Finsupp.prod, Nat.support_factorization, hS,
        Finset.prod_insert (show p ∉ ({q, t} : Finset ℕ) by simp [hpq.ne, hpt.ne]),
        Finset.prod_pair hqt.ne]
      ring
    have hcop_pq : (p ^ a).Coprime (q ^ b) :=
      ((Nat.coprime_primes hpp hqp).mpr hpq.ne).pow a b
    have hcop_pqt : (p ^ a * q ^ b).Coprime (t ^ c) :=
      Nat.Coprime.mul_left
        (((Nat.coprime_primes hpp htp).mpr hpt.ne).pow a c)
        (((Nat.coprime_primes hqp htp).mpr hqt.ne).pow b c)
    have hsig_m : ArithmeticFunction.sigma 1 v =
        ArithmeticFunction.sigma 1 (p ^ a) *
        ArithmeticFunction.sigma 1 (q ^ b) *
        ArithmeticFunction.sigma 1 (t ^ c) := by
      rw [hv_eq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_pqt,
          ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_pq]
    have h1 := mul_sigma_prime_pow_lt (e := a) hpp
    have h2 := mul_sigma_prime_pow_lt (e := b) hqp
    have h3 := mul_sigma_prime_pow_lt (e := c) htp
    have hprod : (p - 1) * (q - 1) * (t - 1) * ArithmeticFunction.sigma 1 v < p * q * t * v := by
      calc (p - 1) * (q - 1) * (t - 1) * ArithmeticFunction.sigma 1 v
          = ((p - 1) * ArithmeticFunction.sigma 1 (p ^ a)) *
            ((q - 1) * ArithmeticFunction.sigma 1 (q ^ b)) *
            ((t - 1) * ArithmeticFunction.sigma 1 (t ^ c)) := by
              rw [hsig_m]; ring
        _ < (p * p ^ a) * (q * q ^ b) * (t * t ^ c) :=
              Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3
        _ = p * q * t * v := by rw [hv_eq]; ring
    rw [hsig] at hprod
    have hbound : r * (p - 1) * (q - 1) * (t - 1) < p * q * t := by nlinarith
    have hp2 : p = 2 := by
      by_contra hne
      have hp3 : 3 ≤ p := by have := hpp.two_le; omega
      have hq5 : 5 ≤ q := by
        by_contra hq4
        have : q = 4 := by omega
        subst this; exact absurd hqp (by decide)
      have ht7 : 7 ≤ t := by
        by_contra ht6
        have : t = 6 := by omega
        subst this; exact absurd htp (by decide)
      have h1' : 2 * p ≤ 3 * (p - 1) := by omega
      have h2' : 4 * q ≤ 5 * (q - 1) := by omega
      have h3' : 6 * t ≤ 7 * (t - 1) := by omega
      have hpqt : 48 * (p * q * t) ≤ 105 * ((p - 1) * (q - 1) * (t - 1)) := by
        calc 48 * (p * q * t) = (2 * p) * (4 * q) * (6 * t) := by ring
          _ ≤ (3 * (p - 1)) * (5 * (q - 1)) * (7 * (t - 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul h1' h2') h3'
          _ = 105 * ((p - 1) * (q - 1) * (t - 1)) := by ring
      have h3le : 3 * ((p - 1) * (q - 1) * (t - 1)) ≤ r * (p - 1) * (q - 1) * (t - 1) := by
        have := Nat.mul_le_mul_right ((p - 1) * (q - 1) * (t - 1)) hr
        linarith
      have hlt3 : 3 * ((p - 1) * (q - 1) * (t - 1)) < p * q * t := lt_of_le_of_lt h3le hbound
      have h105 : 105 * ((p - 1) * (q - 1) * (t - 1)) < 35 * (p * q * t) := by linarith
      have hpqt_pos : 0 < p * q * t := Nat.mul_pos (Nat.mul_pos hpp.pos hqp.pos) htp.pos
      linarith
    subst hp2
    have hq3 : q = 3 := by
      by_contra hne
      have hq5 : 5 ≤ q := by
        by_contra hq4
        have : q = 4 := by omega
        subst this; exact absurd hqp (by decide)
      have ht7 : 7 ≤ t := by
        by_contra ht6
        have : t = 6 := by omega
        subst this; exact absurd htp (by decide)
      have h2' : 4 * q ≤ 5 * (q - 1) := by omega
      have h3' : 6 * t ≤ 7 * (t - 1) := by omega
      have hqt' : 24 * (q * t) ≤ 35 * ((q - 1) * (t - 1)) := by
        calc 24 * (q * t) = (4 * q) * (6 * t) := by ring
          _ ≤ (5 * (q - 1)) * (7 * (t - 1)) := Nat.mul_le_mul h2' h3'
          _ = 35 * ((q - 1) * (t - 1)) := by ring
      have h3le : 3 * ((q - 1) * (t - 1)) ≤ r * (2 - 1) * (q - 1) * (t - 1) := by
        have := Nat.mul_le_mul_right ((q - 1) * (t - 1)) hr
        linarith
      have hlt3 : 3 * ((q - 1) * (t - 1)) < 2 * (q * t) := by linarith
      have hqt_pos : 0 < q * t := Nat.mul_pos hqp.pos htp.pos
      linarith
    subst hq3
    have ht5 : 5 ≤ t := by
      by_contra ht4
      have : t = 4 := by omega
      subst this; exact absurd htp (by norm_num)
    have hr3 : r = 3 := by
      have hb' : r * (t - 1) * 2 < 3 * t * 2 := by
        have h : r * 2 * (t - 1) < 6 * t := by simpa using hbound
        linarith
      have hlt : r * (t - 1) < 3 * t := lt_of_mul_lt_mul_right hb' (Nat.zero_le _)
      have hr4 : r < 4 := by
        by_contra hge
        have h4 : 4 * (t - 1) ≤ r * (t - 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      omega
    subst hr3
    refine ⟨rfl, ?_⟩
    have ha : 1 ≤ a := Nat.pos_of_ne_zero fun h => by
      have := (Nat.factorization_eq_zero_iff v 2).mp h
      rcases this with h' | h' | h'
      · exact h' hpp
      · exact h' (Nat.dvd_of_mem_primeFactors hmem_p)
      · exact hv_ne0 h'
    have hb : 1 ≤ b := Nat.pos_of_ne_zero fun h => by
      have := (Nat.factorization_eq_zero_iff v 3).mp h
      rcases this with h' | h' | h'
      · exact h' hqp
      · exact h' (Nat.dvd_of_mem_primeFactors hmem_q)
      · exact hv_ne0 h'
    have hc : 1 ≤ c := Nat.pos_of_ne_zero fun h => by
      have := (Nat.factorization_eq_zero_iff v t).mp h
      rcases this with h' | h' | h'
      · exact h' htp
      · exact h' (Nat.dvd_of_mem_primeFactors hmem_t)
      · exact hv_ne0 h'
    have hsig_eq : ArithmeticFunction.sigma 1 (2 ^ a) *
        ArithmeticFunction.sigma 1 (3 ^ b) *
        ArithmeticFunction.sigma 1 (t ^ c) = 2 ^ a * 3 ^ (b + 1) * t ^ c := by
      rw [← hsig_m, hsig, hv_eq, _root_.pow_succ' 3 b]
      ring
    rw [hv_eq]
    by_cases hb1 : b = 1
    · rw [hb1] at hsig_eq ⊢
      exact case_b_one ha hc htp ht5 hsig_eq
    · exact False.elim (case_b_ge_two ha (by omega) hc htp ht5 hsig_eq)
