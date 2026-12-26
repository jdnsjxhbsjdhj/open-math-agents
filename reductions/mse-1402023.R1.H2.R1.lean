import OMAReductions.R_mse_1402023_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mse_1402023_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ n p : ℕ, n ≤ 300 → 0 < n → p.Prime → p ∣ n → p ∣ σ 1 n →
    σ 1 ((σ 1 n) ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (n ^ σ 0 n) →
    n.factorization p ≤ (σ 1 n).factorization p

def H2 : Prop :=
  ∀ n p : ℕ, 300 < n → 0 < n → p.Prime → p ∣ n → p ∣ σ 1 n →
    σ 1 ((σ 1 n) ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (n ^ σ 0 n) →
    n.factorization p ≤ (σ 1 n).factorization p

theorem main : H1 → H2 → OMA.R_mse_1402023_R1.H2 := by
  intro h1 h2 n p
  by_cases hle : n ≤ 300
  · exact h1 n p hle
  · exact h2 n p (by omega)

end OMA.R_mse_1402023_R1_H2_R1
