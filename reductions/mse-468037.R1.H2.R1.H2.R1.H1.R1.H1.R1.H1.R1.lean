import OMAReductions.R_mse_468037_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
Split H1 at q = 300.
-/

namespace OMA.R_mse_468037_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ q m : ℕ, q ≤ 300 → q.Prime → q % 404 = 201 → 1009 ≤ q → q.Coprime m →
    Odd (q * m ^ 2) → Nat.Perfect (q * m ^ 2) →
    101 ∣ m → ¬ 101 ^ 2 ∣ m → 10303 ∣ m → q ∣ σ 1 (m ^ 2) → False

def H2 : Prop :=
  ∀ q m : ℕ, 300 < q → q.Prime → q % 404 = 201 → 1009 ≤ q → q.Coprime m →
    Odd (q * m ^ 2) → Nat.Perfect (q * m ^ 2) →
    101 ∣ m → ¬ 101 ^ 2 ∣ m → 10303 ∣ m → q ∣ σ 1 (m ^ 2) → False

theorem main : H1 → H2 → OMA.R_mse_468037_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 q m
  by_cases hle : q ≤ 300
  · exact h1 q m hle
  · exact h2 q m (by omega)

end OMA.R_mse_468037_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
