import OMAReductions.R_oeis_a185351_R1_H2_R1_H1_R1

/-!
Split H2 at b = 300.
-/

namespace OMA.R_oeis_a185351_R1_H2_R1_H1_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ b k : ℕ, b ≤ 300 → b % 4 = 1 → Odd k → Nat.Coprime 3 k → Nat.Coprime 13 k →
    7 ∣ k → Odd (sigma 1 k) →
    9 ∣ sigma 1 (13 ^ b) * sigma 1 k → ¬ 27 ∣ sigma 1 (13 ^ b) * sigma 1 k →
    13 * (sigma 1 (13 ^ b) * sigma 1 k) ≠ 18 * (13 ^ b * k)

def H2 : Prop :=
  ∀ b k : ℕ, 300 < b → b % 4 = 1 → Odd k → Nat.Coprime 3 k → Nat.Coprime 13 k →
    7 ∣ k → Odd (sigma 1 k) →
    9 ∣ sigma 1 (13 ^ b) * sigma 1 k → ¬ 27 ∣ sigma 1 (13 ^ b) * sigma 1 k →
    13 * (sigma 1 (13 ^ b) * sigma 1 k) ≠ 18 * (13 ^ b * k)

theorem main : H1 → H2 → OMA.R_oeis_a185351_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 b k
  by_cases hle : b ≤ 300
  · exact h1 b k hle
  · exact h2 b k (by omega)

end OMA.R_oeis_a185351_R1_H2_R1_H1_R1_H2_R1
