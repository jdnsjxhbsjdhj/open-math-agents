import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R1

/-!
Split tail 4 ≤ k at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R1_H2_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → (k % 3 = 1 ∨ k % 3 = 2) →
    ∀ᶠ M : ℕ in atTop, ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 M →
      (B : Set ℕ).IsAPOfLengthFree k →
      (B.card : ℝ) ≤ (M : ℝ) / exp ((log (log M)) ^ 17)

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → (k % 3 = 1 ∨ k % 3 = 2) →
    ∀ᶠ M : ℕ in atTop, ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 M →
      (B : Set ℕ).IsAPOfLengthFree k →
      (B.card : ℝ) ≤ (M : ℝ) / exp ((log (log M)) ^ 17)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R1_H2_R1
