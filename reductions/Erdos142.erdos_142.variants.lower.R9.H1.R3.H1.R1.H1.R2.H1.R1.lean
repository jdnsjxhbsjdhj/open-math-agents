import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9_H1_R3_H1_R1_H1_R2

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R3_H1_R1_H1_R2_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∃ D : ℝ, 0 ≤ D ∧ ∀ (A : Finset ℕ),
    (A : Set ℕ).IsAPOfLengthFree k → ∀ j : ℕ,
      ((A ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1))).card : ℝ) ≤
        (2 : ℝ) ^ j * D / (j + 1 : ℝ) ^ 2

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∃ D : ℝ, 0 ≤ D ∧ ∀ (A : Finset ℕ),
    (A : Set ℕ).IsAPOfLengthFree k → ∀ j : ℕ,
      ((A ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1))).card : ℝ) ≤
        (2 : ℝ) ^ j * D / (j + 1 : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R3_H1_R1_H1_R2.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R3_H1_R1_H1_R2_H1_R1
