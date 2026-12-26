import OMAReductions.R_Erdos1053_erdos_1053_variants_guy_R2

/-!
Split H1 (k ≥ 3) at k = 303.
-/

namespace OMA.R_Erdos1053_erdos_1053_variants_guy_R2_H1_R1

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ k : ℕ, k ≥ 3 → k ≤ 303 → ∃ B : ℕ, ∀ n : ℕ, Nat.IsPerfectFor n 1 k →
    ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p → p ≤ B

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∃ B : ℕ, ∀ n : ℕ, Nat.IsPerfectFor n 1 k →
    ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p → p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1053_erdos_1053_variants_guy_R2.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos1053_erdos_1053_variants_guy_R2_H1_R1
