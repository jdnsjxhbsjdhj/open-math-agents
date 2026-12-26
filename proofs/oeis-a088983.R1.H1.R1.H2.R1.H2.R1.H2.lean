import OMAReductions.R_oeis_a088983_R1_H1_R1_H2_R1_H2_R1

/-!
# oeis-a088983.R1.H1.R1.H2.R1.H2.R1.H2: the step holds

Write N = 2^a 3^b with a, b ≥ 1, N ≥ 33, N = 4 (mod 5), N = 2 (mod 7), and 9N+1, 18N+1 prime.
We show that 36N - 1 or 36N + 1 does not have exactly two distinct prime factors.

1. Parity. Modulo 5, 3 = 2^3, so N = 2^(a+3b) and N = 4 = 2^2 gives a + 3b = 2 (mod 4). Modulo 7,
   2 = 3^2, so N = 3^(2a+b) and N = 2 = 3^2 gives 2a + b = 2 (mod 6), so b is even. Hence
   (a mod 4, b mod 4) is (0, 2) or (2, 0).
2. Class (0, 2): with a = 4m and b + 2 = 4n, 36N + 1 = 4X^4 + 1 = (2X(X+1)+1)(2X(X-1)+1) with
   X = 2^m 3^n (Sophie Germain), and 5 divides one factor. Lifting the exponent at 2 and at 3
   shows that this factor is not a power of 5, so 36N + 1 has at least three prime factors
   (`sg_plus`, Theorem SG, proved with Mathlib only).
3. Class (2, 0): by N = 2 (mod 7), (a mod 3, b mod 6) is (0, 2), (1, 0) or (2, 4).
   - (0, 2): a = 6 and b = 8 (mod 12), so N = 2^6 3^2 = 4 (mod 13) and 13 divides 36N - 1.
     With a = 2c, b = 2d, 36N - 1 = Y^2 - 1 for Y = 2^(c+1) 3^(d+1) ≥ 36, and `j_sq` of the
     parent says that a prime divisor of Y^2 - 1 is Y - 1 or Y + 1 (or one of three small
     exceptions) once ω(Y^2 - 1) = 2. Neither 12 nor 14 is at least 36.
   - (1, 0): a = 10 and b = 0 (mod 12), so N = 2^10 = 10 (mod 13) and 13 divides 9N + 1 > 13.
   - (2, 4): a = 3u + 2 and b = 3v + 1, so 18N = x^3 with x = 2^(u+1) 3^(v+1) ≥ 6 and
     18N + 1 = (x + 1)(x^2 - x + 1) is not prime.

The first part of the namespace `A088983C22` is Theorem SG with its lemmas; the rest is the class
(2, 0) and the assembly. Only Mathlib and the parent module are used.
-/

namespace A088983C22

/-- Sophie Germain: 4s^4 + 1 = (2s(s+1)+1)(2s(s-1)+1). -/
theorem sophie (s : ℕ) (hs : 1 ≤ s) :
    4 * s ^ 4 + 1 = (2 * (s * (s + 1)) + 1) * (2 * (s * (s - 1)) + 1) := by
  obtain ⟨y, rfl⟩ : ∃ y, s = y + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  ring

/-- The two Sophie Germain factors are coprime: a common prime divides their difference 4s,
so it is 2 (but the factors are odd) or divides s (but the factors are 1 mod s). -/
theorem coprime_factors (s : ℕ) (hs : 1 ≤ s) :
    Nat.Coprime (2 * (s * (s + 1)) + 1) (2 * (s * (s - 1)) + 1) := by
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  have hdiff : 2 * (s * (s + 1)) + 1 = (2 * (s * (s - 1)) + 1) + 4 * s := by
    obtain ⟨y, rfl⟩ : ∃ y, s = y + 1 := ⟨s - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  have h1' : p ∣ (2 * (s * (s - 1)) + 1) + 4 * s := by
    rw [← hdiff]
    exact h1
  have h4s : p ∣ 4 * s := (Nat.dvd_add_right h2).mp h1'
  rcases (Nat.Prime.dvd_mul hp).mp h4s with h4 | hsd
  · have h2' : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by norm_num; exact h4)
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2'
    subst hp2
    omega
  · have hm : p ∣ 2 * (s * (s + 1)) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hsd (s + 1)) 2
    have h1'' : p ∣ 1 := (Nat.dvd_add_right hm).mp h1
    exact hp.ne_one (Nat.dvd_one.mp h1'')

/-- ω(u*v) = 2 with u, v ≥ 2 coprime: both u and v are prime powers. -/
theorem split {u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) (hc : Nat.Coprime u v)
    (h : (u * v).primeFactors.card = 2) : IsPrimePow u ∧ IsPrimePow v := by
  rw [Nat.primeFactors_mul (by omega) (by omega),
    Finset.card_union_of_disjoint hc.disjoint_primeFactors] at h
  have hu1 := (Nat.nonempty_primeFactors.mpr (by omega : 1 < u)).card_pos
  have hv1 := (Nat.nonempty_primeFactors.mpr (by omega : 1 < v)).card_pos
  exact ⟨isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega),
    isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega)⟩

/-- A prime power divisible by 5 is a power of 5. -/
theorem pow_five {M : ℕ} (hpp : IsPrimePow M) (h5 : 5 ∣ M) : ∃ j, M = 5 ^ j := by
  obtain ⟨p, j, hp, -, rfl⟩ := (isPrimePow_nat_iff M).mp hpp
  have e : 5 = p :=
    (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (Nat.Prime.dvd_of_dvd_pow (by norm_num) h5)
  exact ⟨j, by rw [e]⟩

/-- Lifting the exponent at 3: v_3(25^c - 1) = v_3(24) + v_3(c) = 1 + v_3(c), so if 3^m divides
25^c - 1 (c ≠ 0), then 3^(m-1) divides c. -/
theorem lte3 {m c : ℕ} (hc : c ≠ 0) (h : 3 ^ m ∣ 25 ^ c - 1) : 3 ^ (m - 1) ∣ c := by
  have hne : 25 ^ c - 1 ≠ 0 := by
    have : 1 < 25 ^ c := Nat.one_lt_pow hc (by norm_num)
    omega
  have hmul : padicValNat 3 (3 * 8) = padicValNat 3 3 + padicValNat 3 8 :=
    padicValNat.mul (by norm_num) (by norm_num)
  have h33 : padicValNat 3 3 = 1 := padicValNat_self
  have h38 : padicValNat 3 8 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
  have h24 : padicValNat 3 (25 - 1) = 1 := by
    rw [show (25:ℕ) - 1 = 3 * 8 by norm_num, hmul, h33, h38]
  have hv : padicValNat 3 (25 ^ c - 1) = 1 + padicValNat 3 c := by
    have := padicValNat.pow_sub_pow (p := 3) (x := 25) (y := 1) ⟨1, by norm_num⟩ (by norm_num)
      (by norm_num) (by norm_num) hc
    rw [one_pow] at this
    rw [this, h24]
  have hm : m ≤ padicValNat 3 (25 ^ c - 1) := (padicValNat_dvd_iff_le hne).mp h
  exact (padicValNat_dvd_iff_le hc).mpr (by omega)

/-- Lifting the exponent at 2: for even j ≠ 0, v_2(5^j - 1) + 1 = v_2(6) + v_2(4) + v_2(j),
that is v_2(5^j - 1) = 2 + v_2(j). So if 2^m divides 5^j - 1, then 2^(m-2) divides j. -/
theorem lte2 {m j : ℕ} (hj : j ≠ 0) (he : Even j) (h : 2 ^ m ∣ 5 ^ j - 1) : 2 ^ (m - 2) ∣ j := by
  have hne : 5 ^ j - 1 ≠ 0 := by
    have : 1 < 5 ^ j := Nat.one_lt_pow hj (by norm_num)
    omega
  have hv := padicValNat.pow_two_sub_one (x := 5) (n := j) (by norm_num) (by norm_num) hj he
  have h6 : padicValNat 2 (5 + 1) = 1 := by
    rw [show (5:ℕ) + 1 = 2 * 3 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat_self, padicValNat.eq_zero_of_not_dvd (by norm_num)]
  have h4 : padicValNat 2 (5 - 1) = 2 := by
    rw [show (5:ℕ) - 1 = 2 ^ 2 by norm_num, padicValNat.prime_pow]
  have hm : m ≤ padicValNat 2 (5 ^ j - 1) := (padicValNat_dvd_iff_le hne).mp h
  exact (padicValNat_dvd_iff_le hj).mpr (by omega)

/-- 432 K^2 < 25^K for K ≥ 3 (3888 < 15625 at K = 3; the left side grows at most 16/9 times,
the right side 25 times). -/
theorem big_pow {K : ℕ} (hK : 3 ≤ K) : 432 * K ^ 2 < 25 ^ K := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ K hK ih =>
    have h1 : (K + 1) ^ 2 ≤ 25 * K ^ 2 := by nlinarith
    calc 432 * (K + 1) ^ 2 ≤ 432 * (25 * K ^ 2) := Nat.mul_le_mul_left 432 h1
      _ = 25 * (432 * K ^ 2) := by ring
      _ < 25 * 25 ^ K := by omega
      _ = 25 ^ (K + 1) := by ring

/-- The powers of 5 below 3125. -/
theorem five_pow_cases {j : ℕ} (h : 5 ^ j < 3125) :
    5 ^ j = 1 ∨ 5 ^ j = 5 ∨ 5 ^ j = 25 ∨ 5 ^ j = 125 ∨ 5 ^ j = 625 := by
  have hj : j < 5 := by
    by_contra hge
    have : 5 ^ 5 ≤ 5 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at this
    omega
  interval_cases j <;> simp

/-- 5^j odd: if j is odd then 5^j = 2 (mod 3). -/
theorem five_pow_mod3 (k : ℕ) : 5 ^ (2 * k + 1) % 3 = 2 := by
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

/-- The key step. A Sophie Germain factor 2(Xt)+1 with X = 2^m 3^n (m, n ≥ 1) and t = X ± 1
is never a power of 5. -/
theorem factor_absurd {m n X t j : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hX : X = 2 ^ m * 3 ^ n)
    (ht : t = X + 1 ∨ t + 1 = X) (hF : 5 ^ j = 2 * (X * t) + 1) : False := by
  have h2m : 2 ≤ 2 ^ m := by
    calc (2:ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have h3n : 3 ≤ 3 ^ n := by
    calc (3:ℕ) = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hX6 : 6 ≤ X := by
    rw [hX]
    calc (6:ℕ) = 2 * 3 := by norm_num
      _ ≤ 2 ^ m * 3 ^ n := Nat.mul_le_mul h2m h3n
  have htX : t ≤ X + 1 := by omega
  have ht1 : 1 ≤ t := by omega
  -- j ≠ 0
  have hj : j ≠ 0 := by
    rintro rfl
    have : 0 < X * t := Nat.mul_pos (by omega) (by omega)
    rw [pow_zero] at hF
    omega
  -- 5^j = 1 (mod 2X)
  have hmod : 5 ^ j % (2 * X) = 1 := by
    rw [hF, show 2 * (X * t) + 1 = 1 + 2 * X * t by ring, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hdvd : 2 * X ∣ 5 ^ j - 1 := by
    have hdm := Nat.div_add_mod (5 ^ j) (2 * X)
    rw [hmod] at hdm
    exact ⟨5 ^ j / (2 * X), by omega⟩
  have h2 : 2 ^ (m + 1) ∣ 5 ^ j - 1 :=
    dvd_trans ⟨3 ^ n, by rw [hX]; ring⟩ hdvd
  have h3 : 3 ^ n ∣ 5 ^ j - 1 :=
    dvd_trans ⟨2 ^ (m + 1), by rw [hX]; ring⟩ hdvd
  -- j is even, since 3 divides 5^j - 1
  have hjeven : j % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one j with e | e
    · exact e
    · exfalso
      obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k + 1 := ⟨j / 2, by omega⟩
      have h5 := five_pow_mod3 k
      have h3' : 3 ∣ 5 ^ (2 * k + 1) - 1 := dvd_trans (dvd_pow_self 3 (by omega)) h3
      omega
  obtain ⟨c, rfl⟩ : ∃ c, j = 2 * c := ⟨j / 2, by omega⟩
  have hc : c ≠ 0 := by omega
  have e25 : (5:ℕ) ^ (2 * c) = 25 ^ c := by
    rw [pow_mul]
    norm_num
  -- 3-adic: 3^(n-1) ∣ c
  have hc3 : 3 ^ (n - 1) ∣ c := by
    rw [e25] at h3
    exact lte3 hc h3
  -- 2-adic: 2^(m-2) ∣ c
  have hc2 : 2 ^ (m - 2) ∣ c := by
    rcases Nat.lt_or_ge m 2 with hlt | hge
    · rw [show m - 2 = 0 by omega, pow_zero]
      exact one_dvd c
    · have h' : 2 ^ (m + 1 - 2) ∣ 2 * c := lte2 (by omega) (even_two_mul c) h2
      rw [show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ, mul_comm] at h'
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h'
  -- K = 2^(m-2) 3^(n-1) ≤ c
  have hcop : Nat.Coprime (2 ^ (m - 2)) (3 ^ (n - 1)) :=
    Nat.Coprime.pow _ _ (by norm_num)
  have hK : 2 ^ (m - 2) * 3 ^ (n - 1) ∣ c := hcop.mul_dvd_of_dvd_of_dvd hc2 hc3
  have hKc : 2 ^ (m - 2) * 3 ^ (n - 1) ≤ c := Nat.le_of_dvd (by omega) hK
  -- X ≤ 12 K
  have h2le : 2 ^ m ≤ 4 * 2 ^ (m - 2) := by
    rcases Nat.lt_or_ge m 2 with hlt | hge
    · interval_cases m
      simp
    · have e : 2 ^ m = 2 ^ (m - 2) * 2 ^ 2 := by
        rw [← pow_add]
        congr 1
        omega
      rw [e]
      omega
  have h3eq : 3 ^ n = 3 * 3 ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hX12 : X ≤ 12 * (2 ^ (m - 2) * 3 ^ (n - 1)) := by
    rw [hX]
    calc 2 ^ m * 3 ^ n ≤ (4 * 2 ^ (m - 2)) * (3 * 3 ^ (n - 1)) :=
          Nat.mul_le_mul h2le (le_of_eq h3eq)
      _ = 12 * (2 ^ (m - 2) * 3 ^ (n - 1)) := by ring
  -- size: 5^j = 2Xt + 1 ≤ 3X^2 ≤ 432 K^2
  obtain ⟨K, hKdef⟩ : ∃ K, K = 2 ^ (m - 2) * 3 ^ (n - 1) := ⟨_, rfl⟩
  rw [← hKdef] at hKc hX12
  have hsize : 25 ^ c ≤ 432 * K ^ 2 := by
    rw [← e25, hF]
    have h1 : X * t ≤ X * (X + 1) := Nat.mul_le_mul_left X htX
    have h4 : 6 * X ≤ X * X := Nat.mul_le_mul_right X hX6
    have h5 : X * X ≤ (12 * K) * (12 * K) := Nat.mul_le_mul hX12 hX12
    nlinarith
  have hpowc : 25 ^ K ≤ 25 ^ c := Nat.pow_le_pow_right (by norm_num) hKc
  -- so K ≤ 2
  have hK2 : K ≤ 2 := by
    by_contra hgt
    have := big_pow (K := K) (by omega)
    omega
  -- hence n = 1 and m ≤ 3
  have h2pos : 1 ≤ 2 ^ (m - 2) := Nat.one_le_two_pow
  have h3pos : 1 ≤ 3 ^ (n - 1) := Nat.one_le_pow _ _ (by norm_num)
  have hn1 : n = 1 := by
    by_contra hne
    have h33 : 3 ≤ 3 ^ (n - 1) := by
      calc (3:ℕ) = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 3 ^ (n - 1) ≤ K := by
      rw [hKdef]
      exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hm3 : m ≤ 3 := by
    by_contra hgt
    have h44 : 4 ≤ 2 ^ (m - 2) := by
      calc (4:ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ (m - 2) ≤ K := by
      rw [hKdef]
      exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  -- the cases X = 6, 12, 24
  subst hn1
  rw [← e25] at hpowc hsize
  interval_cases m
  · norm_num at hX
    subst hX
    have hb : 5 ^ (2 * c) < 3125 := by omega
    rcases five_pow_cases hb with h | h | h | h | h <;> omega
  · norm_num at hX
    subst hX
    have hb : 5 ^ (2 * c) < 3125 := by omega
    rcases five_pow_cases hb with h | h | h | h | h <;> omega
  · norm_num at hX
    subst hX
    have hb : 5 ^ (2 * c) < 3125 := by omega
    rcases five_pow_cases hb with h | h | h | h | h <;> omega

/-- 5 divides 4X^4 + 1 when 5 does not divide X. -/
theorem five_dvd {X : ℕ} (h : ¬ 5 ∣ X) : 5 ∣ 4 * X ^ 4 + 1 := by
  have key : ∀ r : ℕ, r < 5 → r ≠ 0 → (4 * (r ^ 4 % 5) + 1) % 5 = 0 := by decide
  have hr0 : X % 5 ≠ 0 := fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
  have e : (4 * X ^ 4 + 1) % 5 = (4 * ((X % 5) ^ 4 % 5) + 1) % 5 := by
    rw [← Nat.pow_mod]
    omega
  apply Nat.dvd_of_mod_eq_zero
  rw [e]
  exact key _ (Nat.mod_lt _ (by norm_num)) hr0

/-- Theorem SG. a = 0 (mod 4), a ≥ 4, b = 2 (mod 4): 36·2^a·3^b + 1 does not have exactly two
distinct prime factors. -/
theorem sg_plus {a b : ℕ} (ha : a % 4 = 0) (ha4 : 4 ≤ a) (hb : b % 4 = 2) :
    (36 * (2 ^ a * 3 ^ b) + 1).primeFactors.card ≠ 2 := by
  intro hC
  obtain ⟨m, rfl⟩ : ∃ m, a = 4 * m := ⟨a / 4, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, b + 2 = 4 * n := ⟨(b + 2) / 4, by omega⟩
  have hm : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ m * 3 ^ n := ⟨_, rfl⟩
  have hX6 : 6 ≤ X := by
    rw [hX]
    calc (6:ℕ) = 2 ^ 1 * 3 ^ 1 := by norm_num
      _ ≤ 2 ^ m * 3 ^ n :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hm)
          (Nat.pow_le_pow_right (by norm_num) hn1)
  have hC4 : 36 * (2 ^ (4 * m) * 3 ^ b) + 1 = 4 * X ^ 4 + 1 := by
    have e3 : (3:ℕ) ^ (4 * n) = 9 * 3 ^ b := by
      rw [← hn, pow_add]
      ring
    rw [hX, mul_pow, ← pow_mul, ← pow_mul, mul_comm m 4, mul_comm n 4, e3]
    ring
  have h5X : ¬ 5 ∣ X := by
    rw [hX]
    intro h
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h with h' | h'
    · have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) h'
      omega
    · have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) h'
      omega
  have h5 := five_dvd h5X
  rw [hC4, sophie X (by omega)] at hC
  rw [sophie X (by omega)] at h5
  have hpos1 : 2 ≤ 2 * (X * (X + 1)) + 1 := by
    have : 0 < X * (X + 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hpos2 : 2 ≤ 2 * (X * (X - 1)) + 1 := by
    have : 0 < X * (X - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  obtain ⟨hp1, hp2⟩ := split hpos1 hpos2 (coprime_factors X (by omega)) hC
  rcases (Nat.Prime.dvd_mul (by norm_num)).mp h5 with hF | hF
  · obtain ⟨j, hj⟩ := pow_five hp1 hF
    exact factor_absurd hm hn1 hX (Or.inl rfl) hj.symm
  · obtain ⟨j, hj⟩ := pow_five hp2 hF
    exact factor_absurd hm hn1 hX (Or.inr (by omega)) hj.symm


/-- x^a mod M depends only on a mod d when x^d = 1 (mod M). -/
theorem pow_mod_period {x d M : ℕ} (a : ℕ) (hM : 2 ≤ M) (h : x ^ d % M = 1) :
    x ^ a % M = x ^ (a % d) % M := by
  have e : x ^ a = (x ^ d) ^ (a / d) * x ^ (a % d) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [e, Nat.mul_mod, Nat.pow_mod, h, one_pow, Nat.one_mod_eq_one.mpr (by omega), one_mul,
    Nat.mod_mod]

/-- N = 4 (mod 5) and N = 2 (mod 7) force (a, b) = (0, 2) or (2, 0) (mod 4). -/
theorem square_classes {a b : ℕ} (h5 : (2^a*3^b) % 5 = 4) (h7 : (2^a*3^b) % 7 = 2) :
    (a % 4 = 0 ∧ b % 4 = 2) ∨ (a % 4 = 2 ∧ b % 4 = 0) := by
  have e5 : (2^a*3^b) % 5 = (2^(a%4) * 3^(b%4)) % 5 := by
    rw [Nat.mul_mod, pow_mod_period a (by norm_num) (by norm_num : 2^4 % 5 = 1),
      pow_mod_period b (by norm_num) (by norm_num : 3^4 % 5 = 1), ← Nat.mul_mod]
  have e7 : (2^a*3^b) % 7 = (2^(a%3) * 3^(b%6)) % 7 := by
    rw [Nat.mul_mod, pow_mod_period a (by norm_num) (by norm_num : 2^3 % 7 = 1),
      pow_mod_period b (by norm_num) (by norm_num : 3^6 % 7 = 1), ← Nat.mul_mod]
  rw [e5] at h5
  rw [e7] at h7
  have key5 : ∀ r : ℕ, r < 4 → ∀ s : ℕ, s < 4 → (2^r * 3^s) % 5 = 4 →
      (r + 3 * s) % 4 = 2 := by decide
  have key7 : ∀ r : ℕ, r < 3 → ∀ s : ℕ, s < 6 → (2^r * 3^s) % 7 = 2 → s % 2 = 0 := by decide
  have k5 := key5 (a % 4) (Nat.mod_lt _ (by norm_num)) (b % 4) (Nat.mod_lt _ (by norm_num)) h5
  have k7 := key7 (a % 3) (Nat.mod_lt _ (by norm_num)) (b % 6) (Nat.mod_lt _ (by norm_num)) h7
  omega

/-- 13 divides neither Y - 1 nor Y + 1 for a prime Y ± 1 ≥ 35, so 13 ∣ 36N - 1 contradicts
ω(36N - 1) = 2 when a and b are even (`j_sq` of the parent). -/
theorem kill13 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hea : 2 ∣ a) (heb : 2 ∣ b)
    (hd : 13 ∣ 36 * (2 ^ a * 3 ^ b) - 1)
    (hm : (36 * (2 ^ a * 3 ^ b) - 1).primeFactors.card = 2) : False := by
  obtain ⟨c, rfl⟩ := hea
  obtain ⟨d, rfl⟩ := heb
  rw [OMA.R_oeis_a088983_R1_H1_R1_H2_R1_H2_R1.j_sq_centre] at hd hm
  have hc : 1 ≤ c := by omega
  have hd1 : 1 ≤ d := by omega
  have h4 : 4 ≤ 2 ^ (c + 1) := by
    have : 2 ^ 2 ≤ 2 ^ (c + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have h9 : 9 ≤ 3 ^ (d + 1) := by
    have : 3 ^ 2 ≤ 3 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have h36 : 36 ≤ 2 ^ (c + 1) * 3 ^ (d + 1) := by
    calc 36 = 4 * 9 := by norm_num
      _ ≤ 2 ^ (c + 1) * 3 ^ (d + 1) := Nat.mul_le_mul h4 h9
  rcases OMA.R_oeis_a088983_R1_H1_R1_H2_R1_H2_R1.j_sq (r := 13) (by omega) (by omega)
    (by norm_num) hd hm with h | h | h | h | h <;> omega

/-- 18 · 2^(3u+2) · 3^(3v+1) is the cube of 2^(u+1) · 3^(v+1). -/
theorem cube18 (u v : ℕ) :
    18 * (2 ^ (3 * u + 2) * 3 ^ (3 * v + 1)) = (2 ^ (u + 1) * 3 ^ (v + 1)) ^ 3 := by
  ring

/-- x^3 + 1 = (x + 1)(x^2 - x + 1) is not prime for x ≥ 2. -/
theorem not_prime_cube_succ {x : ℕ} (hx : 2 ≤ x) : ¬ (x ^ 3 + 1).Prime := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  have e : (y + 1) ^ 3 + 1 = (y + 2) * (y ^ 2 + y + 1) := by ring
  rw [e]
  intro hp
  rcases Nat.prime_mul_iff.mp hp with ⟨_, h⟩ | ⟨_, h⟩
  · have h1 : 1 ≤ y := by omega
    have h2 : 1 ≤ y ^ 2 := Nat.one_le_pow _ _ h1
    omega
  · omega

/-- The class a = 2, b = 0 (mod 4) of the step: ω(36N - 1) ≠ 2. -/
theorem class20 {a b : ℕ} (ha4 : a % 4 = 2) (hb4 : b % 4 = 0) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (big : 33 ≤ 2^a*3^b) (h7 : (2^a*3^b) % 7 = 2)
    (p9 : (9*(2^a*3^b)+1).Prime) (p18 : (18*(2^a*3^b)+1).Prime) :
    (36*(2^a*3^b)-1).primeFactors.card ≠ 2 := by
  intro hm
  have e7 : (2^a*3^b) % 7 = (2^(a%3) * 3^(b%6)) % 7 := by
    rw [Nat.mul_mod, pow_mod_period a (by norm_num) (by norm_num : 2^3 % 7 = 1),
      pow_mod_period b (by norm_num) (by norm_num : 3^6 % 7 = 1), ← Nat.mul_mod]
  have e13 : (2^a*3^b) % 13 = (2^(a%12) * 3^(b%3)) % 13 := by
    rw [Nat.mul_mod, pow_mod_period a (by norm_num) (by norm_num : 2^12 % 13 = 1),
      pow_mod_period b (by norm_num) (by norm_num : 3^3 % 13 = 1), ← Nat.mul_mod]
  rw [e7] at h7
  -- (r, s) = (0, 2), (1, 0), (2, 4), encoded as 6r + s = 2, 6, 16
  have key7 : ∀ r : ℕ, r < 3 → ∀ s : ℕ, s < 6 → (2^r * 3^s) % 7 = 2 →
      6 * r + s = 2 ∨ 6 * r + s = 6 ∨ 6 * r + s = 16 := by decide
  have k7 := key7 (a % 3) (Nat.mod_lt _ (by norm_num)) (b % 6) (Nat.mod_lt _ (by norm_num)) h7
  have hr3 : a % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hs6 : b % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have cases7 : (a % 3 = 0 ∧ b % 6 = 2) ∨ (a % 3 = 1 ∧ b % 6 = 0) ∨ (a % 3 = 2 ∧ b % 6 = 4) := by
    omega
  rcases cases7 with ⟨h3, h6⟩ | ⟨h3, h6⟩ | ⟨h3, h6⟩
  · -- a = 6, b = 8 (mod 12): N = 4 (mod 13), so 13 ∣ 36N - 1
    have ha12 : a % 12 = 6 := by omega
    have hb3 : b % 3 = 2 := by omega
    have n13 : (2^a*3^b) % 13 = 4 := by
      rw [e13, ha12, hb3]
      norm_num
    exact kill13 ha hb (by omega) (by omega) (by omega) hm
  · -- a = 10, b = 0 (mod 12): N = 10 (mod 13), so 13 ∣ 9N + 1
    have ha12 : a % 12 = 10 := by omega
    have hb3 : b % 3 = 0 := by omega
    have n13 : (2^a*3^b) % 13 = 10 := by
      rw [e13, ha12, hb3]
      norm_num
    exact OMA.R_oeis_a088983_R1_H1_R1_H2_R1_H2_R1.j_no_prime (r := 13) p9 (by norm_num)
      (by omega) (by omega)
  · -- a = 2 (mod 3), b = 1 (mod 3): 18N is a cube
    obtain ⟨u, rfl⟩ : ∃ u, a = 3 * u + 2 := ⟨a / 3, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, b = 3 * v + 1 := ⟨b / 3, by omega⟩
    rw [cube18] at p18
    have h2 : 2 ≤ 2 ^ (u + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (u + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    have h3 : 1 ≤ 3 ^ (v + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hx : 2 ≤ 2 ^ (u + 1) * 3 ^ (v + 1) := by
      calc 2 = 2 * 1 := by norm_num
        _ ≤ 2 ^ (u + 1) * 3 ^ (v + 1) := Nat.mul_le_mul h2 h3
    exact not_prime_cube_succ hx p18

end A088983C22

theorem OMA.solution : OMA.R_oeis_a088983_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro a b ha hb big h5 h7 _ p9 _ p18
  rcases A088983C22.square_classes h5 h7 with hs | hs
  · exact Or.inr (A088983C22.sg_plus hs.1 (by omega) hs.2)
  · exact Or.inl (A088983C22.class20 hs.1 hs.2 ha hb big h7 p9 p18)
