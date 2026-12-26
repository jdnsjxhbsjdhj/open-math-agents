import OMAReductions.R_mo_235576_R3_H2_R1_H2_R1

/-!
Split H1 at b = 300.
-/

namespace OMA.R_mo_235576_R3_H2_R1_H2_R1_H1_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ b : ℕ, b ≤ 300 → Odd b → b.primeFactors.Nontrivial →
    (∀ p : ℕ, p.Prime → p ∣ b → 5 ≤ p) →
    (¬ 5 ∣ b → 3 ≤ b.primeFactors.card) →
    8 ∣ sigma 1 (b ^ 2) - b ^ 2 →
    3 * (sigma 1 (b ^ 2) - b ^ 2) ≠ b ^ 2 - 1

def H2 : Prop :=
  ∀ b : ℕ, 300 < b → Odd b → b.primeFactors.Nontrivial →
    (∀ p : ℕ, p.Prime → p ∣ b → 5 ≤ p) →
    (¬ 5 ∣ b → 3 ≤ b.primeFactors.card) →
    8 ∣ sigma 1 (b ^ 2) - b ^ 2 →
    3 * (sigma 1 (b ^ 2) - b ^ 2) ≠ b ^ 2 - 1

theorem main : H1 → H2 → OMA.R_mo_235576_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 b
  by_cases hle : b ≤ 300
  · exact h1 b hle
  · exact h2 b (by omega)

end OMA.R_mo_235576_R3_H2_R1_H2_R1_H1_R1
