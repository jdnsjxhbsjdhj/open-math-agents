import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H2_R2

/-!
Split tail 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H2_R2_H2_R1

open Filter Real
open scoped Pointwise

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → 5 ∣ k → ∀ C : ℕ, 1 ≤ C →
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in atTop,
      let t := exp (log (N : ℝ) ^ γ)
      ∀ B : Finset ℕ, (N : ℝ) / t^C ≤ (B.card : ℝ) →
        ((B + B).card : ℝ) ≤ t^C * B.card →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ B

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → 5 ∣ k → ∀ C : ℕ, 1 ≤ C →
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in atTop,
      let t := exp (log (N : ℝ) ^ γ)
      ∀ B : Finset ℕ, (N : ℝ) / t^C ≤ (B.card : ℝ) →
        ((B + B).card : ℝ) ≤ t^C * B.card →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ B

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H2_R2.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H2_R2_H2_R1
