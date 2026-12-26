import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2_H1_R2

/-!
Split H1 interval 6 ≤ k at k = 306.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2_H1_R2_H1_R1

open Erdos142 Filter OMA.R_Erdos142_erdos_142_variants_lower_R40

def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → k ≤ 306 → ∃ a : ℝ, 0 < a ∧ ∀ᶠ j : ℕ in atTop,
    ∀ t : ℕ → ℕ, (((Finset.Icc 1 (4 ^ j)).image t).card : ℝ) ≤
      Real.exp ((j : ℝ) ^ a) →
      ∃ c : ℕ, ¬ ((↑((Finset.Icc 1 (4 ^ j)).filter fun x => t x = c) :
        Set ℕ).IsAPOfLengthFree k)

def H2 : Prop :=
  ∀ k : ℕ, 306 < k → ∃ a : ℝ, 0 < a ∧ ∀ᶠ j : ℕ in atTop,
    ∀ t : ℕ → ℕ, (((Finset.Icc 1 (4 ^ j)).image t).card : ℝ) ≤
      Real.exp ((j : ℝ) ^ a) →
      ∃ c : ℕ, ¬ ((↑((Finset.Icc 1 (4 ^ j)).filter fun x => t x = c) :
        Set ℕ).IsAPOfLengthFree k)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2_H1_R2.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 306
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2_H1_R2_H1_R1
