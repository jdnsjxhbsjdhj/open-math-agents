import OMAReductions.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1
import Mathlib

-- Reduction mo-342609.R1.H1.R1.H1.R2.H2.R1.H1.R1.H1.R1.H1.R1 of step
-- mo-342609.R1.H1.R1.H1.R2.H2.R1.H1.R1.H1.R1.H1
-- Credit: @bigdegenenergy
-- The step asks that no window square u (odd, prime to 3, at least five prime factors, one of
-- them 1 mod 3, divisible by 5, 7 and 11, with the 5-witness and the 7-witness) satisfies
-- sigma(u) = u + phi(u).
-- Proved here (mod 11 obstruction): 121 divides u, so 110 = phi(121) divides phi(u), and a
-- solution has 11 dividing sigma(u) = prod sigma(q^e), so 11 divides some sigma(q^e) with e even.
-- Over ZMod 11, (x - 1) (1 + x + ... + x^e) = x^(e+1) - 1. If x = 1 the sum is e + 1, so
-- e % 11 = 10. Otherwise x^(e+1) = 1 with e + 1 odd and x /= 1, so x has order 5:
-- x = 3, 4, 5 or 9 and 5 | e + 1.
-- So a solution has a prime factor q with (q % 11 = 1 and e % 11 = 10) or
-- (q % 11 in 3, 4, 5, 9 and e % 5 = 4).
-- Left: such squares with 13 dividing u (H1) and with 13 not dividing u (H2).

namespace OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1

open ArithmeticFunction Finset

/-- Window squares divisible by 5, 7, 11 and 13, with the 5-, 7- and 11-witnesses. -/
def H1 : Prop := ∀ u : ℕ, Odd u → IsSquare u → ¬ 3 ∣ u → 5 ≤ u.primeFactors.card →
  (∃ p ∈ u.primeFactors, p % 3 = 1) → 5 ∣ u →
  (∃ q ∈ u.primeFactors, q % 5 = 1 ∧ u.factorization q % 5 = 4) → 7 ∣ u →
  (∃ q ∈ u.primeFactors, (q % 7 = 1 ∧ u.factorization q % 7 = 6) ∨
    ((q % 7 = 2 ∨ q % 7 = 4) ∧ u.factorization q % 3 = 2)) → 11 ∣ u →
  (∃ q ∈ u.primeFactors, (q % 11 = 1 ∧ u.factorization q % 11 = 10) ∨
    ((q % 11 = 3 ∨ q % 11 = 4 ∨ q % 11 = 5 ∨ q % 11 = 9) ∧ u.factorization q % 5 = 4)) →
  13 ∣ u →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  sigma 1 u ≠ u + u.totient

/-- Window squares divisible by 5, 7 and 11 but not 13, with the 5-, 7- and 11-witnesses. -/
def H2 : Prop := ∀ u : ℕ, Odd u → IsSquare u → ¬ 3 ∣ u → 5 ≤ u.primeFactors.card →
  (∃ p ∈ u.primeFactors, p % 3 = 1) → 5 ∣ u →
  (∃ q ∈ u.primeFactors, q % 5 = 1 ∧ u.factorization q % 5 = 4) → 7 ∣ u →
  (∃ q ∈ u.primeFactors, (q % 7 = 1 ∧ u.factorization q % 7 = 6) ∨
    ((q % 7 = 2 ∨ q % 7 = 4) ∧ u.factorization q % 3 = 2)) → 11 ∣ u →
  (∃ q ∈ u.primeFactors, (q % 11 = 1 ∧ u.factorization q % 11 = 10) ∨
    ((q % 11 = 3 ∨ q % 11 = 4 ∨ q % 11 = 5 ∨ q % 11 = 9) ∧ u.factorization q % 5 = 4)) →
  ¬ 13 ∣ u →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  sigma 1 u ≠ u + u.totient

lemma zmod11_cases (x : ZMod 11) (h1 : x ≠ 1) (n : ℕ) (hn : x ^ n = 1) (hodd : n % 2 = 1) :
    (x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 9) ∧ n % 5 = 0 := by
  have h10 : ∀ y : ZMod 11, y = 0 ∨ y ^ 10 = 1 := by decide
  rcases h10 x with h0 | h10x
  · rw [h0, zero_pow (by omega)] at hn
    exact absurd hn (by decide)
  · have e : x ^ n = x ^ (n % 10) := by
      conv_lhs => rw [← Nat.mod_add_div n 10, pow_add, pow_mul, h10x, one_pow, mul_one]
    rw [e] at hn
    have hr : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 5 ∨ n % 10 = 7 ∨ n % 10 = 9 := by omega
    rcases hr with r | r | r | r | r
    · rw [r, pow_one] at hn
      exact absurd hn h1
    · rw [r] at hn
      have c : ∀ y : ZMod 11, y ≠ 1 → y ^ 3 ≠ 1 := by decide
      exact absurd hn (c x h1)
    · rw [r] at hn
      have c : ∀ y : ZMod 11, y ≠ 1 → y ^ 5 = 1 → y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 9 := by decide
      exact ⟨c x h1 hn, by omega⟩
    · rw [r] at hn
      have c : ∀ y : ZMod 11, y ≠ 1 → y ^ 7 ≠ 1 := by decide
      exact absurd hn (c x h1)
    · rw [r] at hn
      have c : ∀ y : ZMod 11, y ≠ 1 → y ^ 9 ≠ 1 := by decide
      exact absurd hn (c x h1)

lemma key11 (p m : ℕ) (h : 11 ∣ ∑ j ∈ range (2 * m + 1), p ^ j) :
    (p % 11 = 1 ∧ (2 * m) % 11 = 10) ∨
      ((p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 9) ∧ (2 * m) % 5 = 4) := by
  have hz : ((∑ j ∈ range (2 * m + 1), p ^ j : ℕ) : ZMod 11) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  have hv := ZMod.val_natCast 11 p
  by_cases h1 : (p : ZMod 11) = 1
  · left
    rw [h1] at hz
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hz
    have hd : 11 ∣ 2 * m + 1 := (ZMod.natCast_eq_zero_iff _ _).mp hz
    rw [h1] at hv
    have hv1 : (1 : ZMod 11).val = 1 := rfl
    omega
  · right
    have g := geom_sum_mul (p : ZMod 11) (2 * m + 1)
    rw [hz, zero_mul] at g
    have hp : (p : ZMod 11) ^ (2 * m + 1) = 1 := by linear_combination -g
    obtain ⟨hx, h5⟩ := zmod11_cases _ h1 _ hp (by omega)
    refine ⟨?_, by omega⟩
    rcases hx with hx | hx | hx | hx
    · left
      rw [hx] at hv
      have hv3 : (3 : ZMod 11).val = 3 := rfl
      omega
    · right; left
      rw [hx] at hv
      have hv4 : (4 : ZMod 11).val = 4 := rfl
      omega
    · right; right; left
      rw [hx] at hv
      have hv5 : (5 : ZMod 11).val = 5 := rfl
      omega
    · right; right; right
      rw [hx] at hv
      have hv9 : (9 : ZMod 11).val = 9 := rfl
      omega

lemma eleven_witness {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u) (h11 : 11 ∣ u)
    (h : sigma 1 u = u + u.totient) :
    ∃ q ∈ u.primeFactors, (q % 11 = 1 ∧ u.factorization q % 11 = 10) ∨
      ((q % 11 = 3 ∨ q % 11 = 4 ∨ q % 11 = 5 ∨ q % 11 = 9) ∧ u.factorization q % 5 = 4) := by
  have p11 : Nat.Prime 11 := by norm_num
  have h121 : 11 * 11 ∣ u := OMA.R_mo_342609_R1_H1_R1.sq_dvd p11 hsq h11
  have ht : 11 ∣ u.totient := by
    have hd := Nat.totient_dvd_of_dvd h121
    have e : Nat.totient (11 * 11) = 11 * 10 := by
      rw [show 11 * 11 = 11 ^ (1 + 1) by norm_num, Nat.totient_prime_pow_succ p11]
      norm_num
    rw [e] at hd
    exact dvd_trans (dvd_mul_right 11 10) hd
  have hs11 : 11 ∣ sigma 1 u := by
    rw [h]
    exact dvd_add (dvd_trans (dvd_mul_right 11 11) h121) ht
  have hs : sigma 1 u = ∏ p ∈ u.primeFactors, sigma 1 (p ^ u.factorization p) := by
    rw [isMultiplicative_sigma.multiplicative_factorization (sigma 1) hu]
    rfl
  rw [hs] at hs11
  obtain ⟨q, hq, hdq⟩ := (Prime.dvd_finsetProd_iff p11.prime _).mp hs11
  obtain ⟨r, hr⟩ := hsq
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hu hr
  have he : u.factorization q = 2 * r.factorization q := by
    rw [hr, Nat.factorization_mul hr0 hr0]
    simp only [Finsupp.add_apply]
    ring
  rw [he, sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hq)] at hdq
  refine ⟨q, hq, ?_⟩
  rw [he]
  exact key11 q (r.factorization q) hdq

theorem main : H1 → H2 → OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 u hodd hsq h3 hc hex h5 hw h7 hw7 h11 hup hlow h
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact absurd hodd (by decide)
  have hw11 := eleven_witness hu0 hsq h11 h
  by_cases h13 : 13 ∣ u
  · exact h1 u hodd hsq h3 hc hex h5 hw h7 hw7 h11 hw11 h13 hup hlow h
  · exact h2 u hodd hsq h3 hc hex h5 hw h7 hw7 h11 hw11 h13 hup hlow h

end OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1
