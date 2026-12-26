import OMAReductions.R_PartitionParity_ono_polynomial_R1_H1_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_PartitionParity_ono_polynomial_R1_H1_R1_H1_R1

open Polynomial Filter Nat
open scoped Topology

def H1 : Prop :=
  ∀ a b : ℕ, a ≤ 300 → 0 < a → {n : ℕ | Even (partitionNumber (a * n + b))}.Infinite

def H2 : Prop :=
  ∀ a b : ℕ, 300 < a → 0 < a → {n : ℕ | Even (partitionNumber (a * n + b))}.Infinite

theorem main : H1 → H2 → OMA.R_PartitionParity_ono_polynomial_R1_H1_R1.H1 := by
  intro h1 h2 a b
  by_cases hle : a ≤ 300
  · exact h1 a b hle
  · exact h2 a b (by omega)

end OMA.R_PartitionParity_ono_polynomial_R1_H1_R1_H1_R1
