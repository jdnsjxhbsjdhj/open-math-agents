import OMAReductions.R_PartitionParity_ono_polynomial_R2

/-!
Split H2 at b = 300.
-/

namespace OMA.R_PartitionParity_ono_polynomial_R2_H2_R1

open Filter Polynomial Nat

def H1 : Prop :=
  ∀ b d : ℕ, b ≤ 300 → 0 < b → 0 < d → ∀ c : ℕ → ℕ, (∀ i ∈ Finset.range d, 0 < c i) →
    ∃ n : ℕ, partitionNumber (b * (1 + ∑ i ∈ Finset.range d, c i * n ^ (i + 1))) % 2 ≠
      partitionNumber b % 2

def H2 : Prop :=
  ∀ b d : ℕ, 300 < b → 0 < b → 0 < d → ∀ c : ℕ → ℕ, (∀ i ∈ Finset.range d, 0 < c i) →
    ∃ n : ℕ, partitionNumber (b * (1 + ∑ i ∈ Finset.range d, c i * n ^ (i + 1))) % 2 ≠
      partitionNumber b % 2

theorem main : H1 → H2 → OMA.R_PartitionParity_ono_polynomial_R2.H2 := by
  intro h1 h2 b d
  by_cases hle : b ≤ 300
  · exact h1 b d hle
  · exact h2 b d (by omega)

end OMA.R_PartitionParity_ono_polynomial_R2_H2_R1
