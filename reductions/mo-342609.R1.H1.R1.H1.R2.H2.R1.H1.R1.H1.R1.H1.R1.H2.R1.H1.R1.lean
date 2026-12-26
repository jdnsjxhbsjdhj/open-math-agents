import OMAReductions.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

open ArithmeticFunction Finset

/-- If 3221 is absent, it divides the sum of the two support products. -/
def H1 : Prop := ∀ u : ℕ, Odd u → IsSquare u → ¬ 3 ∣ u → 5 ≤ u.primeFactors.card →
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
  (∀ p ∈ u.primeFactors, p = 5 ∨ p = 7 ∨ p = 11 ∨ 61 ≤ p) →
  u.factorization 11 % 5 = 4 →
  16105 ∣ u + u.totient → (¬ 3221 ∣ u ∧ 3221 ∣ ((∏ p ∈ u.primeFactors, p) + ∏ p ∈ u.primeFactors, (p - 1)) ∧ 1331 ∣ u + u.totient) →
  sigma 1 u ≠ u + u.totient

/-- The square has precisely five prime factors including 3221. -/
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
  (∀ p ∈ u.primeFactors, p = 5 ∨ p = 7 ∨ p = 11 ∨ 61 ≤ p) →
  u.factorization 11 % 5 = 4 →
  16105 ∣ u + u.totient → (3221 ∣ u ∧ u.primeFactors.card = 5) →
  sigma 1 u ≠ u + u.totient

/-- With 3221 in the support, no prime-power divisor sum is divisible by 23. -/
def H3 : Prop := ∀ u : ℕ, Odd u → IsSquare u → ¬ 3 ∣ u → 5 ≤ u.primeFactors.card →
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
  (∀ p ∈ u.primeFactors, p = 5 ∨ p = 7 ∨ p = 11 ∨ 61 ≤ p) →
  u.factorization 11 % 5 = 4 →
  16105 ∣ u + u.totient → (3221 ∣ u ∧ 6 ≤ u.primeFactors.card ∧ 1331 ∣ u + u.totient ∧
    ∀ p ∈ u.primeFactors, ¬ 23 ∣ sigma 1 (p ^ u.factorization p)) →
  sigma 1 u ≠ u + u.totient

lemma prime3221 : Nat.Prime 3221 := by norm_num

lemma support_dvd {u : ℕ} (hn : ¬ 3221 ∣ u)
    (hd : 16105 ∣ u + u.totient) : 3221 ∣ ((∏ p ∈ u.primeFactors, p) + ∏ p ∈ u.primeFactors, (p - 1)) := by
  have h : 3221 ∣ u + u.totient := dvd_trans (by decide) hd
  have hmul := dvd_mul_of_dvd_left h (∏ p ∈ u.primeFactors, p)
  rw [add_mul, Nat.totient_mul_prod_primeFactors, ← mul_add] at hmul
  exact (prime3221.coprime_iff_not_dvd.mpr hn).dvd_of_dvd_mul_left hmul

lemma eleven_cube {u : ℕ} (hu : u ≠ 0) (he : u.factorization 11 % 5 = 4) :
    1331 ∣ u + u.totient := by
  have hp : Nat.Prime 11 := by norm_num
  have hd : 11 ^ 4 ∣ u := (hp.pow_dvd_iff_le_factorization hu).mpr (by omega)
  have ht := Nat.totient_dvd_of_dvd hd
  have hv : (11 ^ 4 : ℕ).totient = 1331 * 10 := by
    rw [show (4 : ℕ) = 3 + 1 by decide, Nat.totient_prime_pow_succ hp]
    decide
  rw [hv] at ht
  exact dvd_add (dvd_trans (by decide) hd) (dvd_trans (dvd_mul_right _ _) ht)

lemma excludes23 {u : ℕ} (hu : u ≠ 0) (hd : 3221 ∣ u)
    (hb : ∀ p ∈ u.primeFactors, p = 5 ∨ p = 7 ∨ p = 11 ∨ 61 ≤ p)
    (h : sigma 1 u = u + u.totient) :
    ∀ p ∈ u.primeFactors, ¬ 23 ∣ sigma 1 (p ^ u.factorization p) := by
  have ht := Nat.totient_dvd_of_dvd hd
  rw [Nat.totient_prime prime3221] at ht
  have ht23 : 23 ∣ u.totient := dvd_trans (by decide) ht
  intro p hp hp23
  have hs23 := dvd_trans hp23 (OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.pp_dvd (Nat.prime_of_mem_primeFactors hp) hu)
  rw [h] at hs23
  have hdu : 23 ∣ u := by simpa using Nat.dvd_sub hs23 ht23
  have h23 := hb 23 (Nat.mem_primeFactors.mpr ⟨by norm_num, hdu, hu⟩)
  omega

theorem main : H1 → H2 → H3 → OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 u ho hs hpr hc hx h5 hw5 h7 hw7 h11 hw11 h13 hup hlo hb he hd heq
  have hu : u ≠ 0 := by rintro rfl; exact absurd ho (by decide)
  have hcube := eleven_cube hu he
  by_cases h3221 : 3221 ∣ u
  · by_cases hcard : u.primeFactors.card = 5
    · exact h2 u ho hs hpr hc hx h5 hw5 h7 hw7 h11 hw11 h13 hup hlo hb he hd ⟨h3221, hcard⟩ heq
    · exact h3 u ho hs hpr hc hx h5 hw5 h7 hw7 h11 hw11 h13 hup hlo hb he hd
        ⟨h3221, by omega, hcube, excludes23 hu h3221 hb heq⟩ heq
  · exact h1 u ho hs hpr hc hx h5 hw5 h7 hw7 h11 hw11 h13 hup hlo hb he hd
      ⟨h3221, support_dvd h3221 hd, hcube⟩ heq

end OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
