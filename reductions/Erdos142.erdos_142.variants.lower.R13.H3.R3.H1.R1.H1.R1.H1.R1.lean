import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H3_R3_H1_R1_H1_R1

/-!
Split H1 interval 4 ≤ k at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R3_H1_R1_H1_R1_H1_R1

open Erdos142 Filter

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → 2 ≤ k % 5 → ∀ᶠ t : ℕ in atTop,
    ∃ E : Finset ℕ, E.card ≤ t ∧
      ∀ j : ℕ, 2 ^ j < t ^ 2 * r k (2 ^ j) → j ∈ E

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → 2 ≤ k % 5 → ∀ᶠ t : ℕ in atTop,
    ∃ E : Finset ℕ, E.card ≤ t ∧
      ∀ j : ℕ, 2 ^ j < t ^ 2 * r k (2 ^ j) → j ∈ E

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R3_H1_R1_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R3_H1_R1_H1_R1_H1_R1
