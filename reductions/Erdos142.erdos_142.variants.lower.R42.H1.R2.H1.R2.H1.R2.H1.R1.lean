import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2_H1_R2

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2_H1_R2_H1_R1

open Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R42

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → k % 2 = 1 → ∃ B : ℝ, ∀ (j : ℕ) (P : Finset ℕ),
    (∀ p ∈ P, p.Prime ∧ p ≤ 4 * 2 ^ j) → (P : Set ℕ).IsAPOfLengthFree k →
    (P.card : ℝ) * ((j : ℝ) + 1) ^ 3 ≤ B * (2 : ℝ) ^ j

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → k % 2 = 1 → ∃ B : ℝ, ∀ (j : ℕ) (P : Finset ℕ),
    (∀ p ∈ P, p.Prime ∧ p ≤ 4 * 2 ^ j) → (P : Set ℕ).IsAPOfLengthFree k →
    (P.card : ℝ) * ((j : ℝ) + 1) ^ 3 ≤ B * (2 : ℝ) ^ j

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2_H1_R2.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2_H1_R2_H1_R1
