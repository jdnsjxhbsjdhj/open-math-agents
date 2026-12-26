import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H2_R3_H2_R1_H2_R1

/-!
Split tail 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R3_H2_R1_H2_R1_H2_R1

open Filter Real Erdos142

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → k % 5 = 3 ∨ k % 5 = 4 → ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (N : ℝ) < A.card * exp ((2 / 3 : ℝ) * (log (log (N : ℝ))) ^ 20) →
      ¬ (A : Set ℕ).IsAPOfLengthFree k

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → k % 5 = 3 ∨ k % 5 = 4 → ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (N : ℝ) < A.card * exp ((2 / 3 : ℝ) * (log (log (N : ℝ))) ^ 20) →
      ¬ (A : Set ℕ).IsAPOfLengthFree k

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R3_H2_R1_H2_R1_H2_R1
