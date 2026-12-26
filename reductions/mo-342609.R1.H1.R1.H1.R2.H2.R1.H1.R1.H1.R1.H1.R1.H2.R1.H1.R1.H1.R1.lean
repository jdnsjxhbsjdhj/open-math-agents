import OMAReductions.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Reduction mo-342609.R1.H1.R1.H1.R2.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1 of step
-- mo-342609.R1.H1.R1.H1.R2.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1
-- Credit: @bigdegenenergy
-- Proved here (11-witness split): the 11-witness q lies in the support, so q is 5, 7, 11
-- or a prime >= 61. q = 7 and q = 11 fail the residue test (7 and 0 mod 11).
-- q = 5 has residue 5 mod 11, so e_5 = 4 mod 5. Then 1 + 5 + 25 + 125 + 625 = 781 = 11 * 71
-- divides sigma(5^e_5), which divides sigma(u) = u + phi(u).
-- Left: H1 (the 11-witness is 5: e_5 = 4 mod 5 and 781 | u + phi(u)) and
-- H2 (the 11-witness is a prime q >= 61).

namespace OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

open ArithmeticFunction Finset

/-- The 11-witness is 5: e_5 = 4 mod 5 and 781 = 11 * 71 divides u + phi(u). -/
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
  (u.factorization 5 % 5 = 4 ∧ 781 ∣ u + u.totient) →
  sigma 1 u ≠ u + u.totient

/-- The 11-witness is a prime q >= 61. -/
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
  16105 ∣ u + u.totient → (¬ 3221 ∣ u ∧ 3221 ∣ ((∏ p ∈ u.primeFactors, p) + ∏ p ∈ u.primeFactors, (p - 1)) ∧ 1331 ∣ u + u.totient) →
  (∃ q ∈ u.primeFactors, 61 ≤ q ∧ ((q % 11 = 1 ∧ u.factorization q % 11 = 10) ∨
    ((q % 11 = 3 ∨ q % 11 = 4 ∨ q % 11 = 5 ∨ q % 11 = 9) ∧ u.factorization q % 5 = 4))) →
  sigma 1 u ≠ u + u.totient

lemma s5 : (∑ j ∈ range 5, (5 : ℕ) ^ j) = 781 := by decide +kernel

theorem main : H1 → H2 → OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 u ho hs hpr hc hx h5 hw5 h7 hw7 h11 hw11 h13 hup hlo hb he hd hpre heq
  have hu : u ≠ 0 := by rintro rfl; exact absurd ho (by decide)
  obtain ⟨q, hq, hqw⟩ := hw11
  rcases hb q hq with rfl | rfl | rfl | h61
  · have he5 : u.factorization 5 % 5 = 4 := by omega
    have hdv := OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.sig5_dvd
      (by norm_num : Nat.Prime 5) hu he5 heq
    rw [s5] at hdv
    exact h1 u ho hs hpr hc hx h5 hw5 h7 hw7 h11 ⟨5, hq, hqw⟩ h13 hup hlo hb he hd hpre
      ⟨he5, hdv⟩ heq
  · omega
  · omega
  · exact h2 u ho hs hpr hc hx h5 hw5 h7 hw7 h11 ⟨q, hq, hqw⟩ h13 hup hlo hb he hd hpre
      ⟨q, hq, h61, hqw⟩ heq

end OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
