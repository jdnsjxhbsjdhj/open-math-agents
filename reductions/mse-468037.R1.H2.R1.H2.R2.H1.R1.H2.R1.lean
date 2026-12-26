import OMAReductions.R_mse_468037_R1_H2_R1_H2_R2_H1_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_mse_468037_R1_H2_R1_H2_R2_H1_R1_H2_R1

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ k m : ℕ, k ≤ 300 → k % 4 = 1 → k % 20 ≠ 9 → Nat.Coprime 101 m →
    Odd (101 ^ k * m ^ 2) → 51 ∣ m → ¬ 9 ∣ m → ¬ 289 ∣ m →
    13 ∣ m → 307 ∣ m → (169 ∣ m ∨ 307 ^ 2 ∣ m) → (¬ 5 ∣ m) →
    ¬ Nat.Perfect (101 ^ k * m ^ 2)

def H2 : Prop :=
  ∀ k m : ℕ, 300 < k → k % 4 = 1 → k % 20 ≠ 9 → Nat.Coprime 101 m →
    Odd (101 ^ k * m ^ 2) → 51 ∣ m → ¬ 9 ∣ m → ¬ 289 ∣ m →
    13 ∣ m → 307 ∣ m → (169 ∣ m ∨ 307 ^ 2 ∣ m) → (¬ 5 ∣ m) →
    ¬ Nat.Perfect (101 ^ k * m ^ 2)

theorem main : H1 → H2 → OMA.R_mse_468037_R1_H2_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 k m
  by_cases hle : k ≤ 300
  · exact h1 k m hle
  · exact h2 k m (by omega)

end OMA.R_mse_468037_R1_H2_R1_H2_R2_H1_R1_H2_R1
