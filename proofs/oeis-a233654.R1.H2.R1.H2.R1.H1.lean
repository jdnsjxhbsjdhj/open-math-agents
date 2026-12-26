import OMAReductions.R_oeis_a233654_R1_H2_R1_H2_R1
import Mathlib

/-!
Finite case proof for `oeis-a233654.R1.H2.R1.H2.R1.H1`.
For every `313 ≤ n ≤ 612`, either one of `2n - {1, 3, 7, 13}` is prime
(contradicting the hypotheses), or `2n - σ(k)` is prime for one of the 12
values `k ∈ {8, 16, 18, 32, 36, 49, 50, 64, 72, 121, 128, 200}`.
Primality up to 1224 is certified by trial division over the 11 primes ≤ 31.
-/

private def noDivBySmall (m : ℕ) : Bool :=
  (m < 4 || m % 2 != 0) &&
  (m < 9 || m % 3 != 0) &&
  (m < 25 || m % 5 != 0) &&
  (m < 49 || m % 7 != 0) &&
  (m < 121 || m % 11 != 0) &&
  (m < 169 || m % 13 != 0) &&
  (m < 289 || m % 17 != 0) &&
  (m < 361 || m % 19 != 0) &&
  (m < 529 || m % 23 != 0) &&
  (m < 841 || m % 29 != 0) &&
  (m < 961 || m % 31 != 0)

private def isPrimeSmall (m : ℕ) : Bool :=
  2 ≤ m && m ≤ 1224 && noDivBySmall m

private lemma not_dvd_of_check {m q : ℕ} (hq : q * q ≤ m)
    (h : (m < q * q || m % q != 0) = true) : ¬ q ∣ m := by
  intro hd
  have hmod : m % q = 0 := Nat.mod_eq_zero_of_dvd hd
  simp [hmod, Nat.not_lt.mpr hq] at h

private lemma prime_of_isPrimeSmall {m : ℕ} (h : isPrimeSmall m = true) : m.Prime := by
  unfold isPrimeSmall noDivBySmall at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hm2, hmle⟩, hnd⟩
  rcases hnd with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h2, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩, h17⟩, h19⟩, h23⟩, h29⟩, h31⟩
  by_contra hnp
  have hm1 : m ≠ 1 := by omega
  have hqprime : m.minFac.Prime := Nat.minFac_prime hm1
  have hqdvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hqsq : m.minFac * m.minFac ≤ m := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hqle : m.minFac ≤ 34 := by nlinarith
  have hqge : 2 ≤ m.minFac := hqprime.two_le
  set q := m.minFac
  interval_cases q
  · exact not_dvd_of_check hqsq h2 hqdvd
  · exact not_dvd_of_check hqsq h3 hqdvd
  · exact absurd hqprime (by norm_num)
  · exact not_dvd_of_check hqsq h5 hqdvd
  · exact absurd hqprime (by norm_num)
  · exact not_dvd_of_check hqsq h7 hqdvd
  · exact absurd hqprime (by norm_num)
  · exact absurd hqprime (by norm_num)
  · exact absurd hqprime (by norm_num)
  · exact not_dvd_of_check hqsq h11 hqdvd
  · exact absurd hqprime (by norm_num)
  · exact not_dvd_of_check hqsq h13 hqdvd
  · exact absurd hqprime (by norm_num)
  · exact absurd hqprime (by norm_num)
  · exact absurd hqprime (by norm_num)
  · exact not_dvd_of_check hqsq h17 hqdvd
  · exact absurd hqprime (by norm_num)
  · exact not_dvd_of_check hqsq h19 hqdvd
  · exact absurd hqprime (by norm_num)
  · exact absurd hqprime (by norm_num)
  · exact absurd hqprime (by norm_num)
  · exact not_dvd_of_check hqsq h23 hqdvd
  · exact absurd hqprime (by norm_num)
  · exact absurd hqprime (by norm_num)
  · exact absurd hqprime (by norm_num)
  · exact absurd hqprime (by norm_num)
  · exact absurd hqprime (by norm_num)
  · exact not_dvd_of_check hqsq h29 hqdvd
  · exact absurd hqprime (by norm_num)
  · exact not_dvd_of_check hqsq h31 hqdvd
  · exact absurd hqprime (by norm_num)
  · exact absurd hqprime (by norm_num)
  · exact absurd hqprime (by norm_num)

private lemma sum_divisors_prime_pow (p e : ℕ) (hp : p.Prime) :
    ∑ d ∈ (p ^ e).divisors, d = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private lemma sum_divisors_mul_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : ArithmeticFunction.sigma 1 (a * b) =
      ArithmeticFunction.sigma 1 a * ArithmeticFunction.sigma 1 b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma sigma_8 : ∑ d ∈ (8 : ℕ).divisors, d = 15 := by
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, sum_divisors_prime_pow 2 3 (by norm_num)]
  norm_num [Finset.sum_range_succ]

private lemma sigma_16 : ∑ d ∈ (16 : ℕ).divisors, d = 31 := by
  rw [show (16 : ℕ) = 2 ^ 4 by norm_num, sum_divisors_prime_pow 2 4 (by norm_num)]
  norm_num [Finset.sum_range_succ]

private lemma sigma_32 : ∑ d ∈ (32 : ℕ).divisors, d = 63 := by
  rw [show (32 : ℕ) = 2 ^ 5 by norm_num, sum_divisors_prime_pow 2 5 (by norm_num)]
  norm_num [Finset.sum_range_succ]

private lemma sigma_64 : ∑ d ∈ (64 : ℕ).divisors, d = 127 := by
  rw [show (64 : ℕ) = 2 ^ 6 by norm_num, sum_divisors_prime_pow 2 6 (by norm_num)]
  norm_num [Finset.sum_range_succ]

private lemma sigma_128 : ∑ d ∈ (128 : ℕ).divisors, d = 255 := by
  rw [show (128 : ℕ) = 2 ^ 7 by norm_num, sum_divisors_prime_pow 2 7 (by norm_num)]
  norm_num [Finset.sum_range_succ]

private lemma sigma_49 : ∑ d ∈ (49 : ℕ).divisors, d = 57 := by
  rw [show (49 : ℕ) = 7 ^ 2 by norm_num, sum_divisors_prime_pow 7 2 (by norm_num)]
  norm_num [Finset.sum_range_succ]

private lemma sigma_121 : ∑ d ∈ (121 : ℕ).divisors, d = 133 := by
  rw [show (121 : ℕ) = 11 ^ 2 by norm_num, sum_divisors_prime_pow 11 2 (by norm_num)]
  norm_num [Finset.sum_range_succ]

private lemma sigma_18 : ∑ d ∈ (18 : ℕ).divisors, d = 39 := by
  rw [show (18 : ℕ) = 2 ^ 1 * 3 ^ 2 by norm_num, sum_divisors_mul_coprime (by norm_num),
      sum_divisors_prime_pow 2 1 (by norm_num), sum_divisors_prime_pow 3 2 (by norm_num)]
  norm_num [Finset.sum_range_succ]

private lemma sigma_36 : ∑ d ∈ (36 : ℕ).divisors, d = 91 := by
  rw [show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 by norm_num, sum_divisors_mul_coprime (by norm_num),
      sum_divisors_prime_pow 2 2 (by norm_num), sum_divisors_prime_pow 3 2 (by norm_num)]
  norm_num [Finset.sum_range_succ]

private lemma sigma_50 : ∑ d ∈ (50 : ℕ).divisors, d = 93 := by
  rw [show (50 : ℕ) = 2 ^ 1 * 5 ^ 2 by norm_num, sum_divisors_mul_coprime (by norm_num),
      sum_divisors_prime_pow 2 1 (by norm_num), sum_divisors_prime_pow 5 2 (by norm_num)]
  norm_num [Finset.sum_range_succ]

private lemma sigma_72 : ∑ d ∈ (72 : ℕ).divisors, d = 195 := by
  rw [show (72 : ℕ) = 2 ^ 3 * 3 ^ 2 by norm_num, sum_divisors_mul_coprime (by norm_num),
      sum_divisors_prime_pow 2 3 (by norm_num), sum_divisors_prime_pow 3 2 (by norm_num)]
  norm_num [Finset.sum_range_succ]

private lemma sigma_200 : ∑ d ∈ (200 : ℕ).divisors, d = 465 := by
  rw [show (200 : ℕ) = 2 ^ 3 * 5 ^ 2 by norm_num, sum_divisors_mul_coprime (by norm_num),
      sum_divisors_prime_pow 2 3 (by norm_num), sum_divisors_prime_pow 5 2 (by norm_num)]
  norm_num [Finset.sum_range_succ]

private def okN (n : ℕ) : Bool :=
  let m := 2 * n
  isPrimeSmall (m - 1) || isPrimeSmall (m - 3) || isPrimeSmall (m - 7) || isPrimeSmall (m - 13) ||
  isPrimeSmall (m - 15) || isPrimeSmall (m - 31) || isPrimeSmall (m - 39) || isPrimeSmall (m - 57) ||
  isPrimeSmall (m - 63) || isPrimeSmall (m - 91) || isPrimeSmall (m - 93) || isPrimeSmall (m - 127) ||
  isPrimeSmall (m - 133) || isPrimeSmall (m - 195) || isPrimeSmall (m - 255) || isPrimeSmall (m - 465)

private def allOk (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => okN (start + k) && allOk start k

private lemma okN_of_allOk {start : ℕ} :
    ∀ len, allOk start len = true → ∀ n, start ≤ n → n < start + len → okN n = true
  | 0, _, _, hlo, hhi => by omega
  | k + 1, h, n, hlo, hhi => by
    simp only [allOk, Bool.and_eq_true] at h
    by_cases heq : n = start + k
    · subst heq; exact h.1
    · exact okN_of_allOk k h.2 n hlo (by omega)

private lemma allOk_313 : allOk 313 50 = true := by decide
private lemma allOk_363 : allOk 363 50 = true := by decide
private lemma allOk_413 : allOk 413 50 = true := by decide
private lemma allOk_463 : allOk 463 50 = true := by decide
private lemma allOk_513 : allOk 513 50 = true := by decide
private lemma allOk_563 : allOk 563 50 = true := by decide

private lemma okN_all {n : ℕ} (hlo : 312 < n) (hhi : n ≤ 612) : okN n = true := by
  by_cases h1 : n < 363
  · exact okN_of_allOk 50 allOk_313 n (by omega) h1
  by_cases h2 : n < 413
  · exact okN_of_allOk 50 allOk_363 n (by omega) h2
  by_cases h3 : n < 463
  · exact okN_of_allOk 50 allOk_413 n (by omega) h3
  by_cases h4 : n < 513
  · exact okN_of_allOk 50 allOk_463 n (by omega) h4
  by_cases h5 : n < 563
  · exact okN_of_allOk 50 allOk_513 n (by omega) h5
  · exact okN_of_allOk 50 allOk_563 n (by omega) (by omega)

theorem OMA.solution : OMA.R_oeis_a233654_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _hn ha hb hc hd
  have hok := okN_all hlo hhi
  unfold okN at hok
  dsimp only at hok
  simp only [Bool.or_eq_true] at hok
  rcases hok with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact absurd (prime_of_isPrimeSmall h) ha
  · exact absurd (prime_of_isPrimeSmall h) hb
  · exact absurd (prime_of_isPrimeSmall h) hc
  · exact absurd (prime_of_isPrimeSmall h) hd
  · exact ⟨2 * n - 15, prime_of_isPrimeSmall h, by omega, 8, by norm_num, by rw [sigma_8]; omega⟩
  · exact ⟨2 * n - 31, prime_of_isPrimeSmall h, by omega, 16, by norm_num, by rw [sigma_16]; omega⟩
  · exact ⟨2 * n - 39, prime_of_isPrimeSmall h, by omega, 18, by norm_num, by rw [sigma_18]; omega⟩
  · exact ⟨2 * n - 57, prime_of_isPrimeSmall h, by omega, 49, by norm_num, by rw [sigma_49]; omega⟩
  · exact ⟨2 * n - 63, prime_of_isPrimeSmall h, by omega, 32, by norm_num, by rw [sigma_32]; omega⟩
  · exact ⟨2 * n - 91, prime_of_isPrimeSmall h, by omega, 36, by norm_num, by rw [sigma_36]; omega⟩
  · exact ⟨2 * n - 93, prime_of_isPrimeSmall h, by omega, 50, by norm_num, by rw [sigma_50]; omega⟩
  · exact ⟨2 * n - 127, prime_of_isPrimeSmall h, by omega, 64, by norm_num, by rw [sigma_64]; omega⟩
  · exact ⟨2 * n - 133, prime_of_isPrimeSmall h, by omega, 121, by norm_num, by rw [sigma_121]; omega⟩
  · exact ⟨2 * n - 195, prime_of_isPrimeSmall h, by omega, 72, by norm_num, by rw [sigma_72]; omega⟩
  · exact ⟨2 * n - 255, prime_of_isPrimeSmall h, by omega, 128, by norm_num, by rw [sigma_128]; omega⟩
  · exact ⟨2 * n - 465, prime_of_isPrimeSmall h, by omega, 200, by norm_num, by rw [sigma_200]; omega⟩
