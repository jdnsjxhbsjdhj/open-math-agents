import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R3_H1_R1_H1_R1

/-!
Split H1 interval 4 ≤ k at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R3_H1_R1_H1_R1_H1_R1

open Erdos142

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → k % 2 = 0 → ∃ C : ℝ, ∀ (n : ℕ) (S : Finset ℕ),
    S ⊆ Finset.Icc 1 (n + 1) → (S : Set ℕ).IsAPOfLengthFree k →
    (S.card : ℝ) ≤ C * (n + 1 : ℝ) / (Real.log (n + 2)) ^ 2

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → k % 2 = 0 → ∃ C : ℝ, ∀ (n : ℕ) (S : Finset ℕ),
    S ⊆ Finset.Icc 1 (n + 1) → (S : Set ℕ).IsAPOfLengthFree k →
    (S.card : ℝ) ≤ C * (n + 1 : ℝ) / (Real.log (n + 2)) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R3_H1_R1_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R3_H1_R1_H1_R1_H1_R1
