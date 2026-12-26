import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R3_H3_R1

/-!
Split tail 7 ≤ k at k = 307.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R3_H3_R1_H2_R1

open Filter Real Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℕ, 7 ≤ k → k ≤ 307 → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ S : Finset ℕ, (∀ x ∈ S, x < N) →
      (¬ ∃ a d : ℕ, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + i * d ∈ S) →
      (S.card : ℝ) ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ 5

def H2 : Prop :=
  ∀ k : ℕ, 307 < k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ S : Finset ℕ, (∀ x ∈ S, x < N) →
      (¬ ∃ a d : ℕ, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + i * d ∈ S) →
      (S.card : ℝ) ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ 5

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R3_H3_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 307
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R3_H3_R1_H2_R1
