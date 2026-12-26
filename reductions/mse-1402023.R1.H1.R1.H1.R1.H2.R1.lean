import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mse_1402023_R1_H1_R1_H1_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ n a r : ℕ, n ≤ 300 → 0 < a → Even a → Odd r → n = 2 ^ a * r ^ 2 →
    σ 1 ((σ 1 n) ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (n ^ σ 0 n) → False

def H2 : Prop :=
  ∀ n a r : ℕ, 300 < n → 0 < a → Even a → Odd r → n = 2 ^ a * r ^ 2 →
    σ 1 ((σ 1 n) ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (n ^ σ 0 n) → False

theorem main : H1 → H2 → OMA.R_mse_1402023_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n a r
  by_cases h : n ≤ 300
  · exact h1 n a r h
  · exact h2 n a r (Nat.lt_of_not_ge h)

end OMA.R_mse_1402023_R1_H1_R1_H1_R1_H2_R1
