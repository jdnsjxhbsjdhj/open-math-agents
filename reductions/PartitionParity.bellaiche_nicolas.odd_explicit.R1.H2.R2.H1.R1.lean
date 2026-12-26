import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R2

/-!
Split H1 interval 1 < D at D = 301.
-/

namespace OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R2_H1_R1

open Real

def H1 : Prop :=
  ∀ D : ℕ, 1 < D → D ≤ 301 → Squarefree D → D % 24 = 23 → ∃ m : ℕ, m.Coprime 6 ∧
    m ≤ 12 * {p : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2}.ncard + 2 ∧
    Odd (Nat.partitionNumber ((D*m^2+1)/24))

def H2 : Prop :=
  ∀ D : ℕ, 301 < D → Squarefree D → D % 24 = 23 → ∃ m : ℕ, m.Coprime 6 ∧
    m ≤ 12 * {p : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2}.ncard + 2 ∧
    Odd (Nat.partitionNumber ((D*m^2+1)/24))

theorem main : H1 → H2 → OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R2.H1 := by
  intro h1 h2 D hlo
  by_cases hle : D ≤ 301
  · exact h1 D hlo hle
  · exact h2 D (by omega)

end OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R2_H1_R1
