import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ a m : ℕ, a ≤ 300 → 2 ≤ a → Odd m → m.primeFactors.card = 3 →
    (∀ p : ℕ, p.Prime → p ∣ m → 3 ^ (2 * a + 1) ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p < 3 * 3 ^ (2 * a + 1)) →
    4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    (3 ^ (2 * a + 1) - 1) * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

def H2 : Prop :=
  ∀ a m : ℕ, 300 < a → 2 ≤ a → Odd m → m.primeFactors.card = 3 →
    (∀ p : ℕ, p.Prime → p ∣ m → 3 ^ (2 * a + 1) ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p < 3 * 3 ^ (2 * a + 1)) →
    4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    (3 ^ (2 * a + 1) - 1) * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

theorem main : H1 → H2 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 a m
  by_cases hle : a ≤ 300
  · exact h1 a m hle
  · exact h2 a m (by omega)

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
