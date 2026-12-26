import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H1_R1_H2_R2_H2_R1

/-!
Split H1 interval 0 < k at k = 300.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R1_H2_R2_H2_R1_H1_R1

open Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 300 → ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N → (N : ℝ) ≤ A.card * (log (N : ℝ)) ^ 4 →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N → (N : ℝ) ≤ A.card * (log (N : ℝ)) ^ 4 →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 300
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R1_H2_R2_H2_R1_H1_R1
