import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R2_H3_R1

/-!
Split H1 interval 4 ≤ k at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R2_H3_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → ∃ b : ℕ → ℝ, Summable b ∧
    ∀ n : ℕ, ∀ A : Finset ℕ, A ⊆ Ico (2 ^ n) (2 ^ (n + 1)) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) →
      (A.card : ℝ) ≤ (2 : ℝ) ^ n * b n

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → ∃ b : ℕ → ℝ, Summable b ∧
    ∀ n : ℕ, ∀ A : Finset ℕ, A ⊆ Ico (2 ^ n) (2 ^ (n + 1)) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) →
      (A.card : ℝ) ≤ (2 : ℝ) ^ n * b n

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R2_H3_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R2_H3_R1_H1_R1
