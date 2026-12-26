import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H3_R1_H2_R2_H1_R1

/-!
Split tail 4 ≤ k at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R1_H2_R2_H1_R1_H2_R1

open Erdos142 Filter
open OMA.R_Erdos142_erdos_142_variants_lower_R13

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → 2 ≤ k % 5 → ∀ᶠ j : ℕ in atTop,
    ∀ c : ℕ → Fin (4 * j ^ 3), ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 (4 ^ j) ∧ c (a + i * d) = c a

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → 2 ≤ k % 5 → ∀ᶠ j : ℕ in atTop,
    ∀ c : ℕ → Fin (4 * j ^ 3), ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 (4 ^ j) ∧ c (a + i * d) = c a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R1_H2_R2_H1_R1_H2_R1
