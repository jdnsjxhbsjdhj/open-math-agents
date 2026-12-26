import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H2_R2_H1_R1_H1_R1

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R2_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → k % 2 = 1 →
    ∃ C c ε : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 < ε ∧
      ∀ (j : ℕ) (A : Finset ℕ), A ⊆ Finset.range (2 ^ (j + 1)) →
        (A : Set ℕ).IsAPOfLengthFree k →
        (A.card : ℝ) ≤ C * (2 : ℝ) ^ j * Real.exp (-c * (j : ℝ) ^ ε)

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → k % 2 = 1 →
    ∃ C c ε : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 < ε ∧
      ∀ (j : ℕ) (A : Finset ℕ), A ⊆ Finset.range (2 ^ (j + 1)) →
        (A : Set ℕ).IsAPOfLengthFree k →
        (A.card : ℝ) ≤ C * (2 : ℝ) ^ j * Real.exp (-c * (j : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R2_H1_R1_H1_R1_H1_R1
