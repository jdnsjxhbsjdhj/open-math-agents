import OMAReductions.R_mo_470571_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Sub-reduction of mo-470571.R1.H3.R1.H2:
-- Splits the non-Wieferich prime regime for p = n^4 + 1 (even n > 5000, n != 2^k) into:
-- H1: bounded even range 5000 < n <= 20000,
-- H2: general multiplicative-order obstruction for all odd primes p
--     (ruling out 2^(ord_p(2)) <= p^2, and 2^(ord_p(2)/2) + 1 < p^2 when ord_p(2) is even),
-- H3: singly-even open regime n = 2*m (m odd > 10000), sharpened via quartic reciprocity
--     (2^(n^4/4) = -1 mod p => ord_p(2) is even and p^2 | 2^(n^4/4) + 1),
-- H4: doubly-even open regime n = 2^a*m (a >= 2, m odd >= 3, n > 20000), sharpened via
--     quartic reciprocity (2^(n^4/4) = 1 mod p => p^2 | 2^(n^4/4) - 1).

namespace OMA.R_mo_470571_R1_H3_R1_H2_R1

private lemma two_pow_quarter_mod_p (n : ℕ) (heven : Even n) (hp : (n ^ 4 + 1).Prime) :
    (2 : ZMod (n ^ 4 + 1)) ^ (n ^ 4 / 4) = if 4 ∣ n then 1 else -1 := by
  set p : ℕ := n ^ 4 + 1
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := heven
  have hn2k : n = 2 * k := by omega
  have h16 : 16 ∣ n ^ 4 := by
    rw [hn2k]
    refine ⟨k ^ 4, ?_⟩
    ring
  have hp_mod4 : p % 4 = 1 := by
    obtain ⟨t, ht⟩ := h16
    change (n ^ 4 + 1) % 4 = 1
    omega
  have hn2_odd : Odd (n ^ 2 + 1) := by
    rw [hn2k]
    exact ⟨2 * k ^ 2, by ring⟩
  have hleg_jac : legendreSym p (n ^ 2 + 1 : ℕ) = jacobiSym (n ^ 2 + 1 : ℕ) p :=
    jacobiSym.legendreSym.to_jacobiSym p (n ^ 2 + 1 : ℕ)
  have hqr : jacobiSym (n ^ 2 + 1 : ℕ) p = jacobiSym p (n ^ 2 + 1) :=
    jacobiSym.quadratic_reciprocity_one_mod_four' hn2_odd hp_mod4
  have hp_mod : ((p : ℤ) % (n ^ 2 + 1 : ℕ)) = ((2 : ℤ) % (n ^ 2 + 1 : ℕ)) := by
    have h1 : (p : ℤ) = (2 : ℤ) + ((n ^ 2 + 1 : ℕ) : ℤ) * ((n : ℤ) ^ 2 - 1) := by
      simp only [p]; push_cast; ring
    rw [h1, Int.add_mul_emod_self_left]
  have hmod : jacobiSym p (n ^ 2 + 1) = jacobiSym 2 (n ^ 2 + 1) :=
    jacobiSym.mod_left' hp_mod
  have hat2 : jacobiSym 2 (n ^ 2 + 1) = ZMod.χ₈ (n ^ 2 + 1 : ℕ) :=
    jacobiSym.at_two hn2_odd
  have hchi8 : ZMod.χ₈ (n ^ 2 + 1 : ℕ) = if 4 ∣ n then 1 else -1 := by
    rw [ZMod.χ₈_nat_eq_if_mod_eight]
    have hodd_mod2 : (n ^ 2 + 1) % 2 = 1 := by
      rw [hn2k]; ring_nf; omega
    simp only [hodd_mod2, one_ne_zero, ↓reduceIte]
    by_cases h4 : 4 ∣ n
    · obtain ⟨j, rfl⟩ := h4
      have hm8 : ((4 * j) ^ 2 + 1) % 8 = 1 := by ring_nf; omega
      simp [hm8]
    · have hk_odd : k % 2 = 1 := by omega
      have hm8 : (n ^ 2 + 1) % 8 = 5 := by
        rw [hn2k]
        obtain ⟨j, hj⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
        rw [hj]; ring_nf; omega
      simp [h4, hm8]
  have hleg_val : legendreSym p (n ^ 2 + 1 : ℕ) = if 4 ∣ n then 1 else -1 := by
    rw [hleg_jac, hqr, hmod, hat2, hchi8]
  have heuler : ((legendreSym p (n ^ 2 + 1 : ℕ) : ℤ) : ZMod p) =
      (((n ^ 2 + 1 : ℕ) : ℤ) : ZMod p) ^ (p / 2) :=
    legendreSym.eq_pow (p := p) (n ^ 2 + 1 : ℕ)
  have hp_div2 : p / 2 = 2 * (n ^ 4 / 4) := by
    obtain ⟨t, ht⟩ := h16
    change (n ^ 4 + 1) / 2 = 2 * (n ^ 4 / 4)
    omega
  have hsq : ((n : ZMod p) ^ 2 + 1) ^ 2 = (2 : ZMod p) * (n : ZMod p) ^ 2 := by
    have hp0 : ((n ^ 4 + 1 : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
    push_cast at hp0
    linear_combination hp0
  have hn4_neg : (n : ZMod p) ^ 4 = -1 := by
    have hp0 : ((n ^ 4 + 1 : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
    push_cast at hp0
    linear_combination hp0
  have hnpow : ((n : ZMod p) ^ 2) ^ (n ^ 4 / 4) = 1 := by
    obtain ⟨t, ht⟩ := h16
    have hdiv : n ^ 4 / 4 = 2 * (2 * t) := by omega
    rw [hdiv]
    calc ((n : ZMod p) ^ 2) ^ (2 * (2 * t))
        = (n : ZMod p) ^ (2 * (2 * (2 * t))) := by rw [← pow_mul]
      _ = (n : ZMod p) ^ (4 * (2 * t)) := by ring_nf
      _ = ((n : ZMod p) ^ 4) ^ (2 * t) := by rw [pow_mul]
      _ = (-1 : ZMod p) ^ (2 * t) := by rw [hn4_neg]
      _ = ((-1 : ZMod p) ^ 2) ^ t := by rw [pow_mul]
      _ = 1 := by norm_num
  have hpow_eq : (((n ^ 2 + 1 : ℕ) : ℤ) : ZMod p) ^ (p / 2) = (2 : ZMod p) ^ (n ^ 4 / 4) := by
    rw [hp_div2, pow_mul]
    push_cast
    rw [hsq, mul_pow, hnpow, mul_one]
  rw [← hpow_eq, ← heuler, hleg_val]
  split_ifs <;> simp

private lemma two_ne_zero_zmod {p : ℕ} (hp2 : 2 < p) :
    (2 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
  omega

private lemma pow_four_sub_one_factor (q : ℕ) :
    2 ^ (4 * q) - 1 = (2 ^ q - 1) * (2 ^ q + 1) * (2 ^ (2 * q) + 1) := by
  have hx : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by decide)
  have h1 : 2 ^ (4 * q) = (2 ^ q) ^ 4 := by rw [← pow_mul, mul_comm]
  have h2 : 2 ^ (2 * q) = (2 ^ q) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [h1, h2]
  zify [hx, Nat.one_le_pow 4 (2 ^ q) hx]
  ring

private lemma not_dvd_of_zmod_ne_zero {p a : ℕ} (h : (a : ZMod p) ≠ 0) : ¬ (p ∣ a) := by
  intro hd
  exact h ((ZMod.natCast_eq_zero_iff a p).mpr hd)

private lemma coprime_sq_of_not_dvd {p a : ℕ} (hp : p.Prime) (h : ¬ (p ∣ a)) :
    Nat.Coprime (p ^ 2) a :=
  (hp.coprime_iff_not_dvd.mpr h).pow_left 2

private lemma even_of_dvd_two_mul_not_dvd {d q : ℕ} (hd1 : d ∣ 2 * q) (hd2 : ¬ (d ∣ q)) :
    Even d := by
  by_contra hne
  have hodd : Odd d := Nat.not_even_iff_odd.mp hne
  have hcop : Nat.Coprime d 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro h2
    exact hne (even_iff_two_dvd.mpr h2)
  exact hd2 (hcop.dvd_of_dvd_mul_left hd1)

/-- Bounded even cases: no prime p = n^4 + 1 with 5000 < n <= 20000 is a Wieferich prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 5000 < n → n ≤ 20000 → Even n → (n ^ 4 + 1).Prime →
    ¬ ((n ^ 4 + 1) ^ 2 ∣ 2 ^ (n ^ 4) - 1)

/-- Multiplicative-order obstruction: no odd prime p with 2^(ord_p(2)) <= p^2, or with even
    d = ord_p(2) and 2^(d/2) + 1 < p^2, is a Wieferich prime. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p →
    (2 ^ orderOf (2 : ZMod p) ≤ p ^ 2 ∨
      (Even (orderOf (2 : ZMod p)) ∧ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 < p ^ 2)) →
    ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1)

/-- Singly-even open regime (n = 2*m, m odd > 10000): by quartic reciprocity
    2^(n^4/4) = -1 mod p, so p^2 | 2^(n^4) - 1 reduces to p^2 | 2^(n^4/4) + 1
    with large even order 2^(ord_p(2)/2) + 1 >= p^2. -/
def H3 : Prop :=
  ∀ m : ℕ, 10000 < m → Odd m → ((2 * m) ^ 4 + 1).Prime →
    ((2 * m) ^ 4 + 1) ^ 2 ≤ 2 ^ (orderOf (2 : ZMod ((2 * m) ^ 4 + 1)) / 2) + 1 →
    ¬ (((2 * m) ^ 4 + 1) ^ 2 ∣ 2 ^ ((2 * m) ^ 4 / 4) + 1)

/-- Doubly-even open regime (n = 2^a*m, a >= 2, m odd >= 3, n > 20000): by quartic
    reciprocity 2^(n^4/4) = 1 mod p, so p^2 | 2^(n^4) - 1 reduces to p^2 | 2^(n^4/4) - 1
    with large order 2^(ord_p(2)) > p^2. -/
def H4 : Prop :=
  ∀ a m : ℕ, 2 ≤ a → 3 ≤ m → Odd m → 20000 < 2 ^ a * m →
    ((2 ^ a * m) ^ 4 + 1).Prime →
    ((2 ^ a * m) ^ 4 + 1) ^ 2 < 2 ^ orderOf (2 : ZMod ((2 ^ a * m) ^ 4 + 1)) →
    ¬ (((2 ^ a * m) ^ 4 + 1) ^ 2 ∣ 2 ^ ((2 ^ a * m) ^ 4 / 4) - 1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_470571_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 n hn heven hpow hp hdvd
  by_cases hle : n ≤ 20000
  · exact h1 n hn hle heven hp hdvd
  · have hgt : 20000 < n := Nat.lt_of_not_le hle
    set p : ℕ := n ^ 4 + 1 with hp_def
    have hp2 : 2 < p := by
      have h1 : 2 ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left (by omega) 4
      omega
    have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
    have h16 : 16 ∣ n ^ 4 := by
      obtain ⟨k, hk⟩ := heven
      refine ⟨k ^ 4, ?_⟩
      have : n = 2 * k := by omega
      rw [this]; ring
    set q : ℕ := n ^ 4 / 4 with hq_def
    have h4q : 4 * q = n ^ 4 := by
      obtain ⟨t, ht⟩ := h16
      omega
    have hfac : 2 ^ (n ^ 4) - 1 = (2 ^ q - 1) * (2 ^ q + 1) * (2 ^ (2 * q) + 1) := by
      rw [← h4q]
      exact pow_four_sub_one_factor q
    have hquarter := two_pow_quarter_mod_p n heven hp
    have hdvd_p1 : p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
      have : p - 1 = n ^ 4 := Nat.add_sub_cancel _ 1
      rwa [this]
    by_cases h4dvd : 4 ∣ n
    · have hq1 : (2 : ZMod p) ^ q = 1 := by
        simpa [p, q, h4dvd] using hquarter
      have hnd1 : ¬ (p ∣ 2 ^ q + 1) := by
        apply not_dvd_of_zmod_ne_zero
        push_cast
        rw [hq1]
        simpa [one_add_one_eq_two] using h2ne
      have hnd2 : ¬ (p ∣ 2 ^ (2 * q) + 1) := by
        apply not_dvd_of_zmod_ne_zero
        push_cast
        rw [show (2 : ZMod p) ^ (2 * q) = ((2 : ZMod p) ^ q) ^ 2 by rw [← pow_mul, mul_comm]]
        rw [hq1]
        simpa [one_add_one_eq_two] using h2ne
      have hdvd_q : p ^ 2 ∣ 2 ^ q - 1 := by
        rw [hfac] at hdvd
        have hstep1 : p ^ 2 ∣ (2 ^ q - 1) * (2 ^ q + 1) :=
          (coprime_sq_of_not_dvd hp hnd2).dvd_of_dvd_mul_right hdvd
        exact (coprime_sq_of_not_dvd hp hnd1).dvd_of_dvd_mul_right hstep1
      have hord_gt : p ^ 2 < 2 ^ orderOf (2 : ZMod p) := by
        by_contra hle_ord
        exact h2 p hp hp2 (Or.inl (not_lt.mp hle_ord)) hdvd_p1
      set a : ℕ := n.factorization 2
      set m : ℕ := n / 2 ^ a
      have hn_ne : n ≠ 0 := by omega
      have hnm : 2 ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
      have ha2 : 2 ≤ a := by
        have h4pow : 2 ^ 2 ∣ n := h4dvd
        exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn_ne).mp h4pow
      have hm_odd : Odd m := by
        rw [Nat.odd_iff]
        have hnd2m : ¬ (2 ∣ m) := Nat.not_dvd_ordCompl Nat.prime_two hn_ne
        omega
      have hm_ne1 : m ≠ 1 := by
        intro hm1
        have : n = 2 ^ a := by rw [← hnm, hm1, mul_one]
        exact hpow a this
      have hm_ne0 : m ≠ 0 := by
        intro hm0
        rw [hm0, mul_zero] at hnm
        omega
      have hm3 : 3 ≤ m := by
        obtain ⟨j, hj⟩ := hm_odd
        omega
      have hord_am : ((2 ^ a * m) ^ 4 + 1) ^ 2 < 2 ^ orderOf (2 : ZMod ((2 ^ a * m) ^ 4 + 1)) := by
        rw [hnm]
        exact hord_gt
      have hdvd_am : ((2 ^ a * m) ^ 4 + 1) ^ 2 ∣ 2 ^ ((2 ^ a * m) ^ 4 / 4) - 1 := by
        rw [hnm]
        exact hdvd_q
      exact h4 a m ha2 hm3 hm_odd (by rwa [hnm]) (by rwa [hnm]) hord_am hdvd_am
    · have hq_neg : (2 : ZMod p) ^ q = -1 := by
        simpa [p, q, h4dvd] using hquarter
      have hord_even : Even (orderOf (2 : ZMod p)) := by
        have hpow2q : (2 : ZMod p) ^ (2 * q) = 1 := by
          rw [show (2 : ZMod p) ^ (2 * q) = ((2 : ZMod p) ^ q) ^ 2 by rw [← pow_mul, mul_comm]]
          rw [hq_neg]
          norm_num
        have hd1 : orderOf (2 : ZMod p) ∣ 2 * q := orderOf_dvd_of_pow_eq_one hpow2q
        have hd2 : ¬ (orderOf (2 : ZMod p) ∣ q) := by
          intro hdq
          have h1 : (2 : ZMod p) ^ q = 1 := orderOf_dvd_iff_pow_eq_one.mp hdq
          rw [hq_neg] at h1
          have h2zero : (2 : ZMod p) = 0 := by
            have : (1 : ZMod p) + 1 = 0 := by linear_combination -h1
            simpa [one_add_one_eq_two] using this
          exact h2ne h2zero
        exact even_of_dvd_two_mul_not_dvd hd1 hd2
      have hord_ge : p ^ 2 ≤ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 := by
        by_contra hlt_ord
        exact h2 p hp hp2 (Or.inr ⟨hord_even, not_le.mp hlt_ord⟩) hdvd_p1
      have hnd1 : ¬ (p ∣ 2 ^ q - 1) := by
        apply not_dvd_of_zmod_ne_zero
        have h1le : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by decide)
        rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hq_neg]
        intro hzero
        have h2zero : (2 : ZMod p) = 0 := by
          have : (1 : ZMod p) + 1 = 0 := by linear_combination -hzero
          simpa [one_add_one_eq_two] using this
        exact h2ne h2zero
      have hnd2 : ¬ (p ∣ 2 ^ (2 * q) + 1) := by
        apply not_dvd_of_zmod_ne_zero
        push_cast
        rw [show (2 : ZMod p) ^ (2 * q) = ((2 : ZMod p) ^ q) ^ 2 by rw [← pow_mul, mul_comm]]
        rw [hq_neg]
        norm_num
        exact h2ne
      have hdvd_q : p ^ 2 ∣ 2 ^ q + 1 := by
        rw [hfac] at hdvd
        have hstep1 : p ^ 2 ∣ (2 ^ q - 1) * (2 ^ q + 1) :=
          (coprime_sq_of_not_dvd hp hnd2).dvd_of_dvd_mul_right hdvd
        exact (coprime_sq_of_not_dvd hp hnd1).dvd_of_dvd_mul_left hstep1
      obtain ⟨m, hm⟩ := heven
      have h2m : 2 * m = n := by omega
      have hm_gt : 10000 < m := by omega
      have hm_odd : Odd m := by
        rw [Nat.odd_iff]
        omega
      have hord_2m : ((2 * m) ^ 4 + 1) ^ 2 ≤ 2 ^ (orderOf (2 : ZMod ((2 * m) ^ 4 + 1)) / 2) + 1 := by
        rw [h2m]
        exact hord_ge
      have hdvd_2m : ((2 * m) ^ 4 + 1) ^ 2 ∣ 2 ^ ((2 * m) ^ 4 / 4) + 1 := by
        rw [h2m]
        exact hdvd_q
      exact h3 m hm_gt hm_odd (by rwa [h2m]) hord_2m hdvd_2m

end OMA.R_mo_470571_R1_H3_R1_H2_R1
