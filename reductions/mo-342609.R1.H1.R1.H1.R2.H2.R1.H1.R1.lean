import OMAReductions.R_mo_342609_R1_H1_R1_H1_R2_H2_R1
import Mathlib

-- Reduction mo-342609.R1.H1.R1.H1.R2.H2.R1.H1.R1 of step mo-342609.R1.H1.R1.H1.R2.H2.R1.H1
-- Credit: @bigdegenenergy
-- The step asks that no window square u (odd, prime to 3, at least five prime factors, one of
-- them 1 mod 3, divisible by 5) satisfies sigma(u) = u + phi(u).
-- Proved here (mod 5 obstruction): 25 divides u, so 20 = phi(25) divides phi(u), and a solution
-- has 5 dividing sigma(u) = prod sigma(q^e). So 5 divides some sigma(q^e) with e even. Over ZMod 5,
-- (x - 1) (1 + x + ... + x^e) = x^(e+1) - 1, and x^(e+1) = 1 with e + 1 odd forces x = 1
-- (x = 0, 2, 3, 4 give x^(e+1) in 0, 2, 3, 4). Then the sum is e + 1, so 5 divides e + 1.
-- So a solution has a prime factor q with q % 5 = 1 and exponent e % 5 = 4 (so e >= 4).
-- Left: such squares with 7 dividing u (H1) and with 7 not dividing u (H2).

namespace OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1

open ArithmeticFunction Finset

/-- Window squares divisible by 5 and 7, with a prime factor q = 1 mod 5 of exponent 4 mod 5. -/
def H1 : Prop := ∀ u : ℕ, Odd u → IsSquare u → ¬ 3 ∣ u → 5 ≤ u.primeFactors.card →
  (∃ p ∈ u.primeFactors, p % 3 = 1) → 5 ∣ u →
  (∃ q ∈ u.primeFactors, q % 5 = 1 ∧ u.factorization q % 5 = 4) → 7 ∣ u →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  sigma 1 u ≠ u + u.totient

/-- Window squares divisible by 5 but not 7, with a prime factor q = 1 mod 5 of exponent 4 mod 5. -/
def H2 : Prop := ∀ u : ℕ, Odd u → IsSquare u → ¬ 3 ∣ u → 5 ≤ u.primeFactors.card →
  (∃ p ∈ u.primeFactors, p % 3 = 1) → 5 ∣ u →
  (∃ q ∈ u.primeFactors, q % 5 = 1 ∧ u.factorization q % 5 = 4) → ¬ 7 ∣ u →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  sigma 1 u ≠ u + u.totient

lemma zmod5_pow (x : ZMod 5) (h1 : x ≠ 1) (m : ℕ) : x ^ (2 * m + 1) ≠ 1 := by
  have h4 : x = 0 ∨ x ^ 4 = 1 := by revert x; decide
  rcases h4 with h0 | h4
  · rw [h0, zero_pow (by omega)]
    decide
  · rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · have e : x ^ (2 * m + 1) = x * (x ^ 4) ^ k := by
        rw [← pow_mul, hk]; ring
      rw [e, h4, one_pow, mul_one]
      exact h1
    · have e : x ^ (2 * m + 1) = x ^ 3 * (x ^ 4) ^ k := by
        rw [← pow_mul, hk]; ring
      rw [e, h4, one_pow, mul_one]
      have c : ∀ y : ZMod 5, y ≠ 1 → y ^ 3 ≠ 1 := by decide
      exact c x h1

lemma key5 (p m : ℕ) (h : 5 ∣ ∑ j ∈ range (2 * m + 1), p ^ j) : p % 5 = 1 ∧ (2 * m) % 5 = 4 := by
  have hz : ((∑ j ∈ range (2 * m + 1), p ^ j : ℕ) : ZMod 5) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  by_cases h1 : (p : ZMod 5) = 1
  · rw [h1] at hz
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hz
    have hd : 5 ∣ 2 * m + 1 := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have hv := ZMod.val_natCast 5 p
    rw [h1] at hv
    have hv1 : (1 : ZMod 5).val = 1 := rfl
    omega
  · exfalso
    have g := geom_sum_mul (p : ZMod 5) (2 * m + 1)
    rw [hz, zero_mul] at g
    have hp : (p : ZMod 5) ^ (2 * m + 1) = 1 := by linear_combination -g
    exact zmod5_pow _ h1 m hp

lemma five_witness {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u) (h5 : 5 ∣ u)
    (h : sigma 1 u = u + u.totient) :
    ∃ q ∈ u.primeFactors, q % 5 = 1 ∧ u.factorization q % 5 = 4 := by
  have h25 : 5 * 5 ∣ u := OMA.R_mo_342609_R1_H1_R1.sq_dvd Nat.prime_five hsq h5
  have ht : 5 ∣ u.totient := by
    have hd := Nat.totient_dvd_of_dvd h25
    have e : Nat.totient (5 * 5) = 5 * 4 := by
      rw [show 5 * 5 = 5 ^ (1 + 1) by norm_num, Nat.totient_prime_pow_succ Nat.prime_five]
      norm_num
    rw [e] at hd
    exact dvd_trans (dvd_mul_right 5 4) hd
  have hs5 : 5 ∣ sigma 1 u := by
    rw [h]
    exact dvd_add (dvd_trans (dvd_mul_right 5 5) h25) ht
  have hs : sigma 1 u = ∏ p ∈ u.primeFactors, sigma 1 (p ^ u.factorization p) := by
    rw [isMultiplicative_sigma.multiplicative_factorization (sigma 1) hu]
    rfl
  rw [hs] at hs5
  obtain ⟨q, hq, hdq⟩ := (Prime.dvd_finsetProd_iff Nat.prime_five.prime _).mp hs5
  obtain ⟨r, hr⟩ := hsq
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hu hr
  have he : u.factorization q = 2 * r.factorization q := by
    rw [hr, Nat.factorization_mul hr0 hr0]
    simp only [Finsupp.add_apply]
    ring
  rw [he, sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hq)] at hdq
  obtain ⟨k1, k2⟩ := key5 q (r.factorization q) hdq
  exact ⟨q, hq, k1, by rw [he]; exact k2⟩

theorem main : H1 → H2 → OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2 u hodd hsq h3 hc hex h5 hup hlow h
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact absurd hodd (by decide)
  have hw := five_witness hu0 hsq h5 h
  by_cases h7 : 7 ∣ u
  · exact h1 u hodd hsq h3 hc hex h5 hw h7 hup hlow h
  · exact h2 u hodd hsq h3 hc hex h5 hw h7 hup hlow h

end OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1
