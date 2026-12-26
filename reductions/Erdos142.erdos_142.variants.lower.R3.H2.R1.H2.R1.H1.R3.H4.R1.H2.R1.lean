import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R3_H4_R1

/-!
Split tail 5 ≤ k at k = 305.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R3_H4_R1_H2_R1

open Real Filter
open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 305 → ∀ N : ℕ, 3 ≤ N → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (N : ℝ) * exp (-(1 / 4 : ℝ) * log (log (N : ℝ)) ^ (2 : ℝ)) < (S.card : ℝ) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

def H2 : Prop :=
  ∀ k : ℕ, 305 < k → ∀ N : ℕ, 3 ≤ N → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (N : ℝ) * exp (-(1 / 4 : ℝ) * log (log (N : ℝ)) ^ (2 : ℝ)) < (S.card : ℝ) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R3_H4_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 305
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R3_H4_R1_H2_R1
