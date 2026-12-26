import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H2_R1

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H2_R1_H1_R1

open Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → 5 ∣ k → ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (N : ℝ) / exp (log (N : ℝ) ^ γ) < A.card →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → 5 ∣ k → ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (N : ℝ) / exp (log (N : ℝ) ^ γ) < A.card →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H2_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H2_R1_H1_R1
