import OMAStatements.S_oeis_a266214

-- Reduction oeis-a266214.R1 of A266214: Numbers n that are not coprime to the numerator of zeta(2*n)/(Pi^(2*n)).
-- Credit: @eitan654
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a266214_R1

open OMA.S_oeis_a266214

private lemma digits2_sum_two_mul (k : ℕ) :
    (Nat.digits 2 (2 * k)).sum = (Nat.digits 2 k).sum := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < 2 * (k + 1))]
    have hmod : 2 * (k + 1) % 2 = 0 := by omega
    have hdiv : 2 * (k + 1) / 2 = k + 1 := by omega
    simp [hmod, hdiv]

private lemma digits2_sum_two_mul_add_one (k : ℕ) :
    (Nat.digits 2 (2 * k + 1)).sum = (Nat.digits 2 k).sum + 1 := by
  rw [Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < 2 * k + 1)]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hmod, hdiv]
  simp [add_comm]

private lemma digits2_sum_pow_two (a : ℕ) :
    (Nat.digits 2 (2 ^ a)).sum = 1 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ', digits2_sum_two_mul, ih]

private lemma digits2_sum_mul_pow_two (a k : ℕ) :
    (Nat.digits 2 (2 ^ a * k)).sum = (Nat.digits 2 k).sum := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc, digits2_sum_two_mul, ih]

private lemma digits2_sum_eq_zero_iff (m : ℕ) :
    (Nat.digits 2 m).sum = 0 ↔ m = 0 := by
  constructor
  · intro h
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · cases k with
        | zero => rfl
        | succ k =>
          rw [digits2_sum_two_mul] at h
          have hk := ih (k + 1) (by omega) h
          omega
      · rw [digits2_sum_two_mul_add_one] at h
        omega
  · rintro rfl
    simp

private lemma exists_pow_two_of_digits2_sum_eq_one (m : ℕ) (h : (Nat.digits 2 m).sum = 1) :
    ∃ a : ℕ, m = 2 ^ a := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · cases k with
      | zero => simp at h
      | succ k =>
        rw [digits2_sum_two_mul] at h
        obtain ⟨a, ha⟩ := ih (k + 1) (by omega) h
        exact ⟨a + 1, by rw [pow_succ', ← ha]⟩
    · rw [digits2_sum_two_mul_add_one] at h
      have hk0 : k = 0 := (digits2_sum_eq_zero_iff k).mp (by omega)
      exact ⟨0, by omega⟩

private lemma digits2_sum_le_two_of_isSumTwoPow2 {m : ℕ} (h : IsSumTwoPow2 m) :
    (Nat.digits 2 m).sum ≤ 2 := by
  obtain ⟨i, j, rfl⟩ := h
  rcases lt_trichotomy i j with hij | rfl | hji
  · obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
    have heq : 2 ^ i + 2 ^ (i + (d + 1)) = 2 ^ i * (2 * 2 ^ d + 1) := by
      rw [pow_add, pow_succ']
      ring
    rw [heq, digits2_sum_mul_pow_two, digits2_sum_two_mul_add_one, digits2_sum_pow_two]
  · have heq : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ']; ring
    rw [heq, digits2_sum_pow_two]
    omega
  · obtain ⟨d, rfl⟩ : ∃ d, i = j + (d + 1) := ⟨i - j - 1, by omega⟩
    have heq : 2 ^ (j + (d + 1)) + 2 ^ j = 2 ^ j * (2 * 2 ^ d + 1) := by
      rw [pow_add, pow_succ']
      ring
    rw [heq, digits2_sum_mul_pow_two, digits2_sum_two_mul_add_one, digits2_sum_pow_two]

private lemma isSumTwoPow2_of_digits2_sum_le_two (m : ℕ) (hm0 : m ≠ 0) (hm1 : m ≠ 1)
    (h : (Nat.digits 2 m).sum ≤ 2) : IsSumTwoPow2 m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hk0 : k ≠ 0 := by omega
      rw [digits2_sum_two_mul] at h
      by_cases hk1 : k = 1
      · subst hk1
        exact ⟨0, 0, by norm_num⟩
      · obtain ⟨i, j, hij⟩ := ih k (by omega) hk0 hk1 h
        exact ⟨i + 1, j + 1, by rw [hij, pow_succ', pow_succ']; ring⟩
    · rw [digits2_sum_two_mul_add_one] at h
      have hk0 : k ≠ 0 := by omega
      have hk_pos : 1 ≤ (Nat.digits 2 k).sum := by
        by_contra hlt
        have h0 : (Nat.digits 2 k).sum = 0 := by omega
        exact hk0 ((digits2_sum_eq_zero_iff k).mp h0)
      have hk_eq1 : (Nat.digits 2 k).sum = 1 := by omega
      obtain ⟨a, ha⟩ := exists_pow_two_of_digits2_sum_eq_one k hk_eq1
      exact ⟨a + 1, 0, by rw [ha, pow_succ']; ring⟩

private lemma three_le_digits2_sum_iff {m : ℕ} (hm : 1 ≤ m) :
    3 ≤ (Nat.digits 2 m).sum ↔ m ≠ 1 ∧ ¬ IsSumTwoPow2 m := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro rfl
      simp at h
    · intro hsum
      have hle := digits2_sum_le_two_of_isSumTwoPow2 hsum
      omega
  · rintro ⟨hm1, hnot⟩
    by_contra hlt
    exact hnot (isSumTwoPow2_of_digits2_sum_le_two m (by omega) hm1 (by omega))

private lemma factorization_two_of_odd {m : ℕ} (hodd : ¬ (2 ∣ m)) :
    m.factorization 2 = 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · exact Nat.factorization_eq_zero_of_not_dvd hodd

private lemma fac2_two_mul (k : ℕ) :
    (2 * k).factorial.factorization 2 = k + k.factorial.factorization 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (2 * (k + 1)).factorial =
        2 * (k + 1) * (2 * k + 1) * (2 * k).factorial := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [hstep, Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero _),
      Nat.factorization_mul (by positivity) (by omega),
      Nat.factorization_mul (by decide) (by omega)]
    simp only [Finsupp.coe_add, Pi.add_apply]
    have h2 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
    have hodd : (2 * k + 1).factorization 2 = 0 :=
      factorization_two_of_odd (by omega)
    have hfac_succ : (k + 1).factorial.factorization 2 =
        (k + 1).factorization 2 + k.factorial.factorization 2 := by
      rw [Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _)]
      simp
    rw [h2, hodd, ih, hfac_succ]
    omega

private lemma fac2_two_mul_add_one (k : ℕ) :
    (2 * k + 1).factorial.factorization 2 = (2 * k).factorial.factorization 2 := by
  rw [Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _)]
  simp [factorization_two_of_odd (m := 2 * k + 1) (by omega)]

private lemma legendre_two (m : ℕ) :
    m.factorial.factorization 2 + (Nat.digits 2 m).sum = m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · cases k with
      | zero => simp
      | succ k =>
        rw [fac2_two_mul, digits2_sum_two_mul]
        have hk := ih (k + 1) (by omega)
        omega
    · rw [fac2_two_mul_add_one, fac2_two_mul, digits2_sum_two_mul_add_one]
      have hk := ih k (by omega)
      omega

private lemma two_dvd_r_num_iff {n : ℕ} (hn : 1 ≤ n)
    (hb_odd : ¬ (2 ∣ (bernoulli (2 * n)).num.natAbs))
    (hb_den2 : 2 ∣ (bernoulli (2 * n)).den)
    (hb_den4 : ¬ (4 ∣ (bernoulli (2 * n)).den)) :
    2 ∣ (r n).num.natAbs ↔ 3 ≤ (Nat.digits 2 n).sum := by
  set b : ℚ := bernoulli (2 * n) with hb_def
  have hb_num_ne : b.num.natAbs ≠ 0 := by
    intro h0
    apply hb_odd
    rw [h0]
    exact dvd_zero 2
  have hb_den_ne : b.den ≠ 0 := b.den_nz
  have hr_den_ne : (r n).den ≠ 0 := (r n).den_nz
  have hfac_ne : (2 * n).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hpow_ne : 2 ^ (2 * n - 1) ≠ 0 := pow_ne_zero _ (by decide)
  have hr_eq : (r n) = (2 : ℚ) ^ (2 * n - 1) * b / ((2 * n).factorial : ℚ) := rfl
  have hq : ((r n).num : ℚ) / ((r n).den : ℚ) =
      (2 : ℚ) ^ (2 * n - 1) * ((b.num : ℚ) / (b.den : ℚ)) / ((2 * n).factorial : ℚ) := by
    rw [Rat.num_div_den, Rat.num_div_den, hr_eq]
  have hq_cross : ((r n).num : ℚ) * (b.den : ℚ) * ((2 * n).factorial : ℚ) =
      ((r n).den : ℚ) * (2 : ℚ) ^ (2 * n - 1) * (b.num : ℚ) := by
    have hden1 : ((r n).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr_den_ne
    have hden2 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_den_ne
    have hden3 : ((2 * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hfac_ne
    field_simp [hden1, hden2, hden3] at hq
    linarith
  have hz_cross : (r n).num * (b.den : ℤ) * ((2 * n).factorial : ℤ) =
      ((r n).den : ℤ) * (2 : ℤ) ^ (2 * n - 1) * b.num := by
    exact_mod_cast hq_cross
  have hnat_cross : (r n).num.natAbs * b.den * (2 * n).factorial =
      (r n).den * 2 ^ (2 * n - 1) * b.num.natAbs := by
    have h := congrArg Int.natAbs hz_cross
    have h2 : Int.natAbs (2 : ℤ) = 2 := rfl
    simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow, h2] at h
    exact h
  have hr_num_ne : (r n).num.natAbs ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_mul] at hnat_cross
    have hpos : 0 < (r n).den * 2 ^ (2 * n - 1) * b.num.natAbs := by
      exact Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hr_den_ne)
        (Nat.pos_of_ne_zero hpow_ne)) (Nat.pos_of_ne_zero hb_num_ne)
    omega
  have hv := congrArg (fun m : ℕ => m.factorization 2) hnat_cross
  rw [Nat.factorization_mul (Nat.mul_ne_zero hr_num_ne hb_den_ne) hfac_ne,
    Nat.factorization_mul hr_num_ne hb_den_ne,
    Nat.factorization_mul (Nat.mul_ne_zero hr_den_ne hpow_ne) hb_num_ne,
    Nat.factorization_mul hr_den_ne hpow_ne] at hv
  simp only [Finsupp.coe_add, Pi.add_apply] at hv
  have hvb_num : b.num.natAbs.factorization 2 = 0 := factorization_two_of_odd hb_odd
  have hvb_den : b.den.factorization 2 = 1 := by
    have hge1 : 1 ≤ b.den.factorization 2 :=
      (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hb_den_ne).mp hb_den2
    have hlt2 : b.den.factorization 2 < 2 := by
      by_contra hge2
      push Not at hge2
      have h4 : 2 ^ 2 ∣ b.den :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hb_den_ne).mpr hge2
      exact hb_den4 (by simpa using h4)
    omega
  have hvpow : (2 ^ (2 * n - 1)).factorization 2 = 2 * n - 1 := by
    rw [Nat.Prime.factorization_pow Nat.prime_two]
    simp
  have hleg : (2 * n).factorial.factorization 2 + (Nat.digits 2 n).sum = 2 * n := by
    have h := legendre_two (2 * n)
    rwa [digits2_sum_two_mul] at h
  rw [hvb_num, hvb_den, hvpow] at hv
  have hbal : (r n).num.natAbs.factorization 2 + 2 =
      (r n).den.factorization 2 + (Nat.digits 2 n).sum := by
    omega
  have hcop : (r n).num.natAbs.factorization 2 = 0 ∨ (r n).den.factorization 2 = 0 := by
    by_contra hboth
    push Not at hboth
    have h1' : 2 ∣ (r n).num.natAbs :=
      (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hr_num_ne).mpr (by omega)
    have h2' : 2 ∣ (r n).den :=
      (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hr_den_ne).mpr (by omega)
    have hdvd : 2 ∣ Nat.gcd (r n).num.natAbs (r n).den := Nat.dvd_gcd h1' h2'
    rw [(r n).reduced] at hdvd
    omega
  rw [Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hr_num_ne]
  omega

private lemma eq_two_pow_of_only_prime_two {m : ℕ} (hm : m ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p ∣ m)) : ∃ k : ℕ, m = 2 ^ k := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · exact ⟨0, by simp [hm1]⟩
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      have hp2 : p = 2 := by
        by_contra hne
        exact h p hp hne hpm
      subst hp2
      obtain ⟨q, rfl⟩ := hpm
      have hq0 : q ≠ 0 := by omega
      have hq_lt : q < 2 * q := by omega
      obtain ⟨k, rfl⟩ := ih q hq_lt hq0 (fun p hp hne hdvd => h p hp hne (dvd_mul_of_dvd_right hdvd 2))
      exact ⟨k + 1, by rw [pow_succ']⟩

/-- The 2-adic part of the von Staudt-Clausen theorem for even Bernoulli numbers:
for every `n ≥ 1`, the reduced numerator of `bernoulli (2 * n)` is odd and its reduced
denominator is divisible by `2` but not by `4`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ¬ (2 ∣ (bernoulli (2 * n)).num.natAbs) ∧
    2 ∣ (bernoulli (2 * n)).den ∧
    ¬ (4 ∣ (bernoulli (2 * n)).den)

/-- No odd prime divides `g n = gcd(n, numerator(2^(2n-1) * B(2n) / (2n)!))`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p ∣ g n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266214.main := by
  intro h1 h2
  have hpow : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, g n = 2 ^ k := by
    intro n hn
    have hgn0 : g n ≠ 0 := Nat.gcd_ne_zero_left (by omega)
    exact eq_two_pow_of_only_prime_two hgn0 (h2 n hn)
  refine ⟨?_, hpow⟩
  intro n hn
  obtain ⟨k, hk⟩ := hpow n hn
  have hne1_iff : g n ≠ 1 ↔ 2 ∣ g n := by
    rw [hk]
    cases k with
    | zero => simp
    | succ k =>
      have hne : 2 ^ (k + 1) ≠ 1 := by
        have : 2 ≤ 2 ^ (k + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hdvd : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
      simp [hdvd]
  obtain ⟨hb_odd, hb_den2, hb_den4⟩ := h1 n hn
  rw [hne1_iff, g, Nat.dvd_gcd_iff, ← even_iff_two_dvd,
    two_dvd_r_num_iff hn hb_odd hb_den2 hb_den4]
  constructor
  · rintro ⟨heven, h3⟩
    have hn2 : 2 * (n / 2) = n := by
      obtain ⟨m, rfl⟩ := heven
      omega
    have hhalf_pos : 1 ≤ n / 2 := by omega
    rw [← hn2, digits2_sum_two_mul] at h3
    exact ⟨heven, (three_le_digits2_sum_iff hhalf_pos).mp h3⟩
  · rintro ⟨heven, hne1, hnot⟩
    have hn2 : 2 * (n / 2) = n := by
      obtain ⟨m, rfl⟩ := heven
      omega
    have hhalf_pos : 1 ≤ n / 2 := by omega
    refine ⟨heven, ?_⟩
    rw [← hn2, digits2_sum_two_mul]
    exact (three_le_digits2_sum_iff hhalf_pos).mpr ⟨hne1, hnot⟩

end OMA.R_oeis_a266214_R1
