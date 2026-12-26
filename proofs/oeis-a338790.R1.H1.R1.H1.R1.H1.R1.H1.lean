import OMAReductions.R_oeis_a338790_R1_H1_R1_H1_R1_H1_R1

/-!
Prove `OMA.R_oeis_a338790_R1_H1_R1_H1_R1_H1_R1.H1`:
no integer `0 < n ≤ 300` with `n % 4 = 2` and a prime square factor satisfies `rad n ^ 2 = sigma 1 n`.
Since `2 ∣ n` and `4 ∤ n`, any prime `q` with `q ^ 2 ∣ n` is odd, so `2 * q ^ 2 ∣ n`,
forcing `q ∈ {3, 5, 7, 11}`. Checking the 14 resulting candidates shows `rad n ^ 2 ≠ sigma 1 n`.
-/

namespace OMA_a338790_R1_H1_R1_H1_R1_H1_R1_H1

open OMA.S_oeis_a338790 (rad)
open ArithmeticFunction

private lemma ne_of_two_mul_prime_pow {p a : ℕ} (hp : p.Prime) (hp2 : 2 ≠ p) (ha : 0 < a)
    (hne : (2 * p) ^ 2 ≠ 3 * ∑ i ∈ Finset.range (a + 1), p ^ i) :
    rad (2 * p ^ a) ^ 2 ≠ sigma 1 (2 * p ^ a) := by
  have hcop : Nat.Coprime 2 (p ^ a) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h)).pow_right a
  have hpf : (2 * p ^ a).primeFactors = {2, p} := by
    rw [Nat.primeFactors_mul (by norm_num) (pow_ne_zero a hp.ne_zero),
      Nat.prime_two.primeFactors, Nat.primeFactors_prime_pow ha.ne' hp]
    ext x
    simp
  have hrad : rad (2 * p ^ a) = 2 * p := by
    unfold rad
    rw [hpf, Finset.prod_pair hp2]
  have hsig : sigma 1 (2 * p ^ a) = 3 * ∑ i ∈ Finset.range (a + 1), p ^ i := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
      show (2 : ℕ) = 2 ^ 1 by norm_num, sigma_one_apply_prime_pow Nat.prime_two,
      sigma_one_apply_prime_pow hp,
      show ∑ i ∈ Finset.range (1 + 1), (2 : ℕ) ^ i = 3 by decide]
  rw [hrad, hsig]
  exact hne

private lemma ne_of_two_mul_prime_pow_mul_prime {p a q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp2 : 2 ≠ p) (hq2 : 2 ≠ q) (hpq : p ≠ q) (ha : 0 < a)
    (hne : (2 * p * q) ^ 2 ≠ 3 * (∑ i ∈ Finset.range (a + 1), p ^ i) * (q + 1)) :
    rad (2 * p ^ a * q) ^ 2 ≠ sigma 1 (2 * p ^ a * q) := by
  have h2np : ¬ 2 ∣ p := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h)
  have h2nq : ¬ 2 ∣ q := fun h => hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h)
  have hpnq : ¬ p ∣ q := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hcop1 : Nat.Coprime 2 (p ^ a) := (Nat.prime_two.coprime_iff_not_dvd.mpr h2np).pow_right a
  have hcop2 : Nat.Coprime (2 * p ^ a) q :=
    Nat.Coprime.mul_left (Nat.prime_two.coprime_iff_not_dvd.mpr h2nq)
      ((hp.coprime_iff_not_dvd.mpr hpnq).pow_left a)
  have hpf : (2 * p ^ a * q).primeFactors = {2, p, q} := by
    rw [Nat.primeFactors_mul (mul_ne_zero (by norm_num) (pow_ne_zero a hp.ne_zero)) hq.ne_zero,
      Nat.primeFactors_mul (by norm_num) (pow_ne_zero a hp.ne_zero),
      Nat.prime_two.primeFactors, Nat.primeFactors_prime_pow ha.ne' hp, hq.primeFactors]
    ext x
    simp
  have hrad : rad (2 * p ^ a * q) = 2 * p * q := by
    unfold rad
    rw [hpf, Finset.prod_insert (by simp [hp2, hq2]), Finset.prod_pair hpq]
    ring
  have hsig : sigma 1 (2 * p ^ a * q) = 3 * (∑ i ∈ Finset.range (a + 1), p ^ i) * (q + 1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop2,
      isMultiplicative_sigma.map_mul_of_coprime hcop1,
      show (2 : ℕ) = 2 ^ 1 by norm_num, sigma_one_apply_prime_pow Nat.prime_two,
      sigma_one_apply_prime_pow hp,
      show q = q ^ 1 by norm_num, sigma_one_apply_prime_pow hq,
      show ∑ i ∈ Finset.range (1 + 1), (2 : ℕ) ^ i = 3 by decide,
      show ∑ i ∈ Finset.range (1 + 1), q ^ i = q + 1 by
        rw [Finset.sum_range_succ, Finset.sum_range_one]; ring]
    rw [pow_one]
  rw [hrad, hsig]
  exact hne

private lemma candidate_cases {n : ℕ} (hle : n ≤ 300) (hmod : n % 4 = 2)
    (hsq : ∃ q : ℕ, q.Prime ∧ q ^ 2 ∣ n) :
    n = 18 ∨ n = 50 ∨ n = 54 ∨ n = 90 ∨ n = 98 ∨ n = 126 ∨ n = 150 ∨
    n = 162 ∨ n = 198 ∨ n = 234 ∨ n = 242 ∨ n = 250 ∨ n = 270 ∨ n = 294 := by
  obtain ⟨q, hqp, hqd⟩ := hsq
  have hq2 : q ≠ 2 := by
    intro h
    subst h
    omega
  have hcop : Nat.Coprime 2 (q ^ 2) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).mp h).symm).pow_right 2
  have h2dvd : 2 ∣ n := by omega
  have hmuldvd : 2 * q ^ 2 ∣ n := hcop.mul_dvd_of_dvd_of_dvd h2dvd hqd
  obtain ⟨k, hk⟩ := hmuldvd
  have hqge3 : 3 ≤ q := by have := hqp.two_le; omega
  have hqle12 : q ≤ 12 := by
    have hkpos : 1 ≤ k := by
      by_contra h
      have h0 : k = 0 := by omega
      rw [h0, mul_zero] at hk
      omega
    nlinarith
  have hqmem : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 := by
    interval_cases q
    · exact Or.inl rfl
    · exact absurd hqp (by norm_num)
    · exact Or.inr (Or.inl rfl)
    · exact absurd hqp (by norm_num)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd hqp (by norm_num)
    · exact absurd hqp (by norm_num)
    · exact absurd hqp (by norm_num)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact absurd hqp (by norm_num)
  rcases hqmem with rfl | rfl | rfl | rfl <;> omega

end OMA_a338790_R1_H1_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a338790_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro n _ hle hmod hsq hrad _ _
  exfalso
  rcases OMA_a338790_R1_H1_R1_H1_R1_H1_R1_H1.candidate_cases hle hmod hsq with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA_a338790_R1_H1_R1_H1_R1_H1_R1_H1.ne_of_two_mul_prime_pow (p := 3) (a := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) hrad
  · exact OMA_a338790_R1_H1_R1_H1_R1_H1_R1_H1.ne_of_two_mul_prime_pow (p := 5) (a := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) hrad
  · exact OMA_a338790_R1_H1_R1_H1_R1_H1_R1_H1.ne_of_two_mul_prime_pow (p := 3) (a := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) hrad
  · exact OMA_a338790_R1_H1_R1_H1_R1_H1_R1_H1.ne_of_two_mul_prime_pow_mul_prime (p := 3) (a := 2) (q := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) hrad
  · exact OMA_a338790_R1_H1_R1_H1_R1_H1_R1_H1.ne_of_two_mul_prime_pow (p := 7) (a := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) hrad
  · exact OMA_a338790_R1_H1_R1_H1_R1_H1_R1_H1.ne_of_two_mul_prime_pow_mul_prime (p := 3) (a := 2) (q := 7)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) hrad
  · exact OMA_a338790_R1_H1_R1_H1_R1_H1_R1_H1.ne_of_two_mul_prime_pow_mul_prime (p := 5) (a := 2) (q := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) hrad
  · exact OMA_a338790_R1_H1_R1_H1_R1_H1_R1_H1.ne_of_two_mul_prime_pow (p := 3) (a := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) hrad
  · exact OMA_a338790_R1_H1_R1_H1_R1_H1_R1_H1.ne_of_two_mul_prime_pow_mul_prime (p := 3) (a := 2) (q := 11)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) hrad
  · exact OMA_a338790_R1_H1_R1_H1_R1_H1_R1_H1.ne_of_two_mul_prime_pow_mul_prime (p := 3) (a := 2) (q := 13)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) hrad
  · exact OMA_a338790_R1_H1_R1_H1_R1_H1_R1_H1.ne_of_two_mul_prime_pow (p := 11) (a := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) hrad
  · exact OMA_a338790_R1_H1_R1_H1_R1_H1_R1_H1.ne_of_two_mul_prime_pow (p := 5) (a := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) hrad
  · exact OMA_a338790_R1_H1_R1_H1_R1_H1_R1_H1.ne_of_two_mul_prime_pow_mul_prime (p := 3) (a := 3) (q := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) hrad
  · exact OMA_a338790_R1_H1_R1_H1_R1_H1_R1_H1.ne_of_two_mul_prime_pow_mul_prime (p := 7) (a := 2) (q := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) hrad
