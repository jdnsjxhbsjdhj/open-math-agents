import OMAReductions.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1
import Mathlib

-- Reduction mo-342609.R1.H1.R1.H1.R2.H2.R1.H1.R1.H1.R1 of step mo-342609.R1.H1.R1.H1.R2.H2.R1.H1.R1.H1
-- Credit: @bigdegenenergy
-- The step asks that no window square u (odd, prime to 3, at least five prime factors, one of
-- them 1 mod 3, divisible by 5 and 7, with a prime q = 1 mod 5 of exponent 4 mod 5) satisfies
-- sigma(u) = u + phi(u).
-- Proved here (mod 7 obstruction): 49 divides u, so 42 = phi(49) divides phi(u), and a solution
-- has 7 dividing sigma(u) = prod sigma(q^e), so 7 divides some sigma(q^e) with e even. Over
-- ZMod 7, (x - 1) (1 + x + ... + x^e) = x^(e+1) - 1. If x = 1 the sum is e + 1, so e % 7 = 6.
-- Otherwise x^(e+1) = 1 with e + 1 odd and x /= 1, so x has order 3: x = 2 or 4 and 3 | e + 1.
-- So a solution has a prime factor q with (q % 7 = 1 and e % 7 = 6) or (q % 7 in 2, 4 and
-- e % 3 = 2).
-- Left: such squares with 11 dividing u (H1) and with 11 not dividing u (H2).

namespace OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1

open ArithmeticFunction Finset

/-- Window squares divisible by 5, 7 and 11, with the 5-witness and the 7-witness. -/
def H1 : Prop := ∀ u : ℕ, Odd u → IsSquare u → ¬ 3 ∣ u → 5 ≤ u.primeFactors.card →
  (∃ p ∈ u.primeFactors, p % 3 = 1) → 5 ∣ u →
  (∃ q ∈ u.primeFactors, q % 5 = 1 ∧ u.factorization q % 5 = 4) → 7 ∣ u →
  (∃ q ∈ u.primeFactors, (q % 7 = 1 ∧ u.factorization q % 7 = 6) ∨
    ((q % 7 = 2 ∨ q % 7 = 4) ∧ u.factorization q % 3 = 2)) → 11 ∣ u →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  sigma 1 u ≠ u + u.totient

/-- Window squares divisible by 5 and 7 but not 11, with the 5-witness and the 7-witness. -/
def H2 : Prop := ∀ u : ℕ, Odd u → IsSquare u → ¬ 3 ∣ u → 5 ≤ u.primeFactors.card →
  (∃ p ∈ u.primeFactors, p % 3 = 1) → 5 ∣ u →
  (∃ q ∈ u.primeFactors, q % 5 = 1 ∧ u.factorization q % 5 = 4) → 7 ∣ u →
  (∃ q ∈ u.primeFactors, (q % 7 = 1 ∧ u.factorization q % 7 = 6) ∨
    ((q % 7 = 2 ∨ q % 7 = 4) ∧ u.factorization q % 3 = 2)) → ¬ 11 ∣ u →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  sigma 1 u ≠ u + u.totient

lemma zmod7_cases (x : ZMod 7) (h1 : x ≠ 1) (n : ℕ) (hn : x ^ n = 1) (hodd : n % 2 = 1) :
    (x = 2 ∨ x = 4) ∧ n % 3 = 0 := by
  have h6 : ∀ y : ZMod 7, y = 0 ∨ y ^ 6 = 1 := by decide
  rcases h6 x with h0 | h6x
  · rw [h0, zero_pow (by omega)] at hn
    exact absurd hn (by decide)
  · have e : x ^ n = x ^ (n % 6) := by
      conv_lhs => rw [← Nat.mod_add_div n 6, pow_add, pow_mul, h6x, one_pow, mul_one]
    rw [e] at hn
    have hr : n % 6 = 1 ∨ n % 6 = 3 ∨ n % 6 = 5 := by omega
    rcases hr with r | r | r
    · rw [r, pow_one] at hn
      exact absurd hn h1
    · rw [r] at hn
      have c : ∀ y : ZMod 7, y ≠ 1 → y ^ 3 = 1 → y = 2 ∨ y = 4 := by decide
      exact ⟨c x h1 hn, by omega⟩
    · rw [r] at hn
      have c : ∀ y : ZMod 7, y ≠ 1 → y ^ 5 ≠ 1 := by decide
      exact absurd hn (c x h1)

lemma key7 (p m : ℕ) (h : 7 ∣ ∑ j ∈ range (2 * m + 1), p ^ j) :
    (p % 7 = 1 ∧ (2 * m) % 7 = 6) ∨ ((p % 7 = 2 ∨ p % 7 = 4) ∧ (2 * m) % 3 = 2) := by
  have hz : ((∑ j ∈ range (2 * m + 1), p ^ j : ℕ) : ZMod 7) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  have hv := ZMod.val_natCast 7 p
  by_cases h1 : (p : ZMod 7) = 1
  · left
    rw [h1] at hz
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hz
    have hd : 7 ∣ 2 * m + 1 := (ZMod.natCast_eq_zero_iff _ _).mp hz
    rw [h1] at hv
    have hv1 : (1 : ZMod 7).val = 1 := rfl
    omega
  · right
    have g := geom_sum_mul (p : ZMod 7) (2 * m + 1)
    rw [hz, zero_mul] at g
    have hp : (p : ZMod 7) ^ (2 * m + 1) = 1 := by linear_combination -g
    obtain ⟨hx, h3⟩ := zmod7_cases _ h1 _ hp (by omega)
    refine ⟨?_, by omega⟩
    rcases hx with hx | hx
    · left
      rw [hx] at hv
      have hv2 : (2 : ZMod 7).val = 2 := rfl
      omega
    · right
      rw [hx] at hv
      have hv4 : (4 : ZMod 7).val = 4 := rfl
      omega

lemma seven_witness {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u) (h7 : 7 ∣ u)
    (h : sigma 1 u = u + u.totient) :
    ∃ q ∈ u.primeFactors, (q % 7 = 1 ∧ u.factorization q % 7 = 6) ∨
      ((q % 7 = 2 ∨ q % 7 = 4) ∧ u.factorization q % 3 = 2) := by
  have p7 : Nat.Prime 7 := by norm_num
  have h49 : 7 * 7 ∣ u := OMA.R_mo_342609_R1_H1_R1.sq_dvd p7 hsq h7
  have ht : 7 ∣ u.totient := by
    have hd := Nat.totient_dvd_of_dvd h49
    have e : Nat.totient (7 * 7) = 7 * 6 := by
      rw [show 7 * 7 = 7 ^ (1 + 1) by norm_num, Nat.totient_prime_pow_succ p7]
      norm_num
    rw [e] at hd
    exact dvd_trans (dvd_mul_right 7 6) hd
  have hs7 : 7 ∣ sigma 1 u := by
    rw [h]
    exact dvd_add (dvd_trans (dvd_mul_right 7 7) h49) ht
  have hs : sigma 1 u = ∏ p ∈ u.primeFactors, sigma 1 (p ^ u.factorization p) := by
    rw [isMultiplicative_sigma.multiplicative_factorization (sigma 1) hu]
    rfl
  rw [hs] at hs7
  obtain ⟨q, hq, hdq⟩ := (Prime.dvd_finsetProd_iff p7.prime _).mp hs7
  obtain ⟨r, hr⟩ := hsq
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hu hr
  have he : u.factorization q = 2 * r.factorization q := by
    rw [hr, Nat.factorization_mul hr0 hr0]
    simp only [Finsupp.add_apply]
    ring
  rw [he, sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hq)] at hdq
  refine ⟨q, hq, ?_⟩
  rw [he]
  exact key7 q (r.factorization q) hdq

theorem main : H1 → H2 → OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 u hodd hsq h3 hc hex h5 hw h7 hup hlow h
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact absurd hodd (by decide)
  have hw7 := seven_witness hu0 hsq h7 h
  by_cases h11 : 11 ∣ u
  · exact h1 u hodd hsq h3 hc hex h5 hw h7 hw7 h11 hup hlow h
  · exact h2 u hodd hsq h3 hc hex h5 hw h7 hw7 h11 hup hlow h

end OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1
