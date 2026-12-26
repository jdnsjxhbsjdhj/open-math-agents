import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R2_H1_R1

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R2_H1_R1_H1_R1

open Real Filter

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ᶠ t : ℝ in atTop,
    ∃ M : ℕ, t ≤ M ∧ (M : ℝ) ≤ exp (t ^ b / 8) ∧
      ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 M → (M : ℝ) ≤ 4 * t * B.card →
        ∃ x d : ℕ, 0 < d ∧ ∀ i ∈ Finset.range k, x + i * d ∈ B

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ᶠ t : ℝ in atTop,
    ∃ M : ℕ, t ≤ M ∧ (M : ℝ) ≤ exp (t ^ b / 8) ∧
      ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 M → (M : ℝ) ≤ 4 * t * B.card →
        ∃ x d : ℕ, 0 < d ∧ ∀ i ∈ Finset.range k, x + i * d ∈ B

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R2_H1_R1_H1_R1
