import OMAReductions.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → (p % 840 = 289 ∨ p % 840 = 529) →
    (p % 11 = 1 ∨ p % 11 = 2 ∨ p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 6 ∨ p % 11 = 9) →
    (p % 13 = 1 ∨ p % 13 = 2 ∨ p % 13 = 3 ∨ p % 13 = 4 ∨ p % 13 = 5 ∨
      p % 13 = 7 ∨ p % 13 = 9 ∨ p % 13 = 10 ∨ p % 13 = 12) →
    (∀ q : ℕ, q ∣ p + 4 → q % 4 ≠ 3) →
    (∀ q : ℕ, q ∣ 4 * p + 1 → q % 4 ≠ 3) →
    (p + 4).Coprime (4 * p + 1) →
    (∀ c d : ℕ, 0 < c → 0 < d → c ^ 2 * d ≤ 144 → ∀ q : ℕ, q ∣ 4 * c ^ 2 * d * p + 1 →
      q % (4 * c * d) = 4 * c * d - 1 → q * q = 4 * c ^ 2 * d * p + 1) →
    (∀ d q : ℕ, 0 < d → ¬ p ∣ d → q ∣ p ^ 2 + 4 * d → 4 * d ∣ q + p →
      q * q = p ^ 2 + 4 * d) →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → (p % 840 = 289 ∨ p % 840 = 529) →
    (p % 11 = 1 ∨ p % 11 = 2 ∨ p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 6 ∨ p % 11 = 9) →
    (p % 13 = 1 ∨ p % 13 = 2 ∨ p % 13 = 3 ∨ p % 13 = 4 ∨ p % 13 = 5 ∨
      p % 13 = 7 ∨ p % 13 = 9 ∨ p % 13 = 10 ∨ p % 13 = 12) →
    (∀ q : ℕ, q ∣ p + 4 → q % 4 ≠ 3) →
    (∀ q : ℕ, q ∣ 4 * p + 1 → q % 4 ≠ 3) →
    (p + 4).Coprime (4 * p + 1) →
    (∀ c d : ℕ, 0 < c → 0 < d → c ^ 2 * d ≤ 144 → ∀ q : ℕ, q ∣ 4 * c ^ 2 * d * p + 1 →
      q % (4 * c * d) = 4 * c * d - 1 → q * q = 4 * c ^ 2 * d * p + 1) →
    (∀ d q : ℕ, 0 < d → ¬ p ∣ d → q ∣ p ^ 2 + 4 * d → 4 * d ∣ q + p →
      q * q = p ^ 2 + 4 * d) →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
