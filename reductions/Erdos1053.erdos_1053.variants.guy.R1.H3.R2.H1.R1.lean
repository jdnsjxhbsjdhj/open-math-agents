import OMAReductions.R_Erdos1053_erdos_1053_variants_guy_R1_H3_R2

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H3_R2_H1_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
open Filter
open scoped Topology

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → Odd k → ∃ A : ℕ, ∀ n : ℕ,
    Nat.IsPerfectFor n 1 k → Odd n → IsSquare n →
    3 * (n.primeFactors.card - 7) < 20 * (n.factorization 3 - 2) →
    n.factorization 3 ≤ A

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → Odd k → ∃ A : ℕ, ∀ n : ℕ,
    Nat.IsPerfectFor n 1 k → Odd n → IsSquare n →
    3 * (n.primeFactors.card - 7) < 20 * (n.factorization 3 - 2) →
    n.factorization 3 ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H3_R2.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H3_R2_H1_R1
