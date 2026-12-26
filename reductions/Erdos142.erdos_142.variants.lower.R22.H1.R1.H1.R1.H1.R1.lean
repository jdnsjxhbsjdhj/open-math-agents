import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R1

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R1_H1_R1

open Real

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ m N : ℕ, 1 ≤ m → exp (A * (m : ℝ) ^ B) ≤ N →
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → N * exp (-(m : ℝ)) ≤ S.card →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ m N : ℕ, 1 ≤ m → exp (A * (m : ℝ) ^ B) ≤ N →
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → N * exp (-(m : ℝ)) ≤ S.card →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R1_H1_R1
