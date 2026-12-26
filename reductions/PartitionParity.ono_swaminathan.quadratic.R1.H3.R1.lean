import OMAReductions.R_PartitionParity_ono_swaminathan_quadratic_R1

/-!
Split H3 interval 1 < D at D = 301.
-/

namespace OMA.R_PartitionParity_ono_swaminathan_quadratic_R1_H3_R1

open Nat PartitionParity

def H1 : Prop :=
  ∀ D : ℕ, 1 < D → D ≤ 301 → Squarefree D → D % 24 = 23 →
    ∀ P : ℕ → Prop, (P = Even ∨ P = Odd) →
      (∃ m : ℕ, m.Coprime 6 ∧ P (partitionNumber ((D * m ^ 2 + 1) / 24))) →
      {m : ℕ | m.Coprime 6 ∧ P (partitionNumber ((D * m ^ 2 + 1) / 24))}.Infinite

def H2 : Prop :=
  ∀ D : ℕ, 301 < D → Squarefree D → D % 24 = 23 →
    ∀ P : ℕ → Prop, (P = Even ∨ P = Odd) →
      (∃ m : ℕ, m.Coprime 6 ∧ P (partitionNumber ((D * m ^ 2 + 1) / 24))) →
      {m : ℕ | m.Coprime 6 ∧ P (partitionNumber ((D * m ^ 2 + 1) / 24))}.Infinite

theorem main : H1 → H2 → OMA.R_PartitionParity_ono_swaminathan_quadratic_R1.H3 := by
  intro h1 h2 D hlo
  by_cases hle : D ≤ 301
  · exact h1 D hlo hle
  · exact h2 D (by omega)

end OMA.R_PartitionParity_ono_swaminathan_quadratic_R1_H3_R1
