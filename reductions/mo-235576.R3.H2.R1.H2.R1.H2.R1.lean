import OMAReductions.R_mo_235576_R3_H2_R1_H2_R1

/-!
Split H2 at b = 300.
-/

namespace OMA.R_mo_235576_R3_H2_R1_H2_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ b q : ℕ, b ≤ 300 → Odd b → b.primeFactors.Nontrivial → q.Prime → 5 ≤ q →
    (∀ p : ℕ, p.Prime → p ∣ b → q < p) →
    (q = 5 → ¬ 7 ∣ b → 3 ≤ b.primeFactors.card) →
    8 ∣ sigma 1 (b ^ 2) - b ^ 2 →
    q * (sigma 1 (b ^ 2) - b ^ 2) ≠ b ^ 2 - 1

def H2 : Prop :=
  ∀ b q : ℕ, 300 < b → Odd b → b.primeFactors.Nontrivial → q.Prime → 5 ≤ q →
    (∀ p : ℕ, p.Prime → p ∣ b → q < p) →
    (q = 5 → ¬ 7 ∣ b → 3 ≤ b.primeFactors.card) →
    8 ∣ sigma 1 (b ^ 2) - b ^ 2 →
    q * (sigma 1 (b ^ 2) - b ^ 2) ≠ b ^ 2 - 1

theorem main : H1 → H2 → OMA.R_mo_235576_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 b q
  by_cases hle : b ≤ 300
  · exact h1 b q hle
  · exact h2 b q (by omega)

end OMA.R_mo_235576_R3_H2_R1_H2_R1_H2_R1
