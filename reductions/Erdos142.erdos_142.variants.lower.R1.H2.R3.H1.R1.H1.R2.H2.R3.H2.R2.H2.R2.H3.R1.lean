import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R2_H2_R2

/-!
Split H3 interval 4 ≤ k at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R2_H2_R2_H3_R1

open Finset Real

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
    ∀ N'' r : ℕ, 2 ≤ r → 3 ≤ N'' → K * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N'' : ℝ) →
      ∀ B' : Finset ℕ, B' ⊆ Finset.range N'' → 2 * N'' < r * B'.card →
        (∃ t'' M'' : ℕ, N'' ≤ 2 * r * M'' ∧ 4 * M'' < r * (B' ∩ Finset.Icc t'' (t'' + M'')).card) →
        ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N'' ∧ ∀ i : Fin k, a + i.val * d ∈ B'

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
    ∀ N'' r : ℕ, 2 ≤ r → 3 ≤ N'' → K * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N'' : ℝ) →
      ∀ B' : Finset ℕ, B' ⊆ Finset.range N'' → 2 * N'' < r * B'.card →
        (∃ t'' M'' : ℕ, N'' ≤ 2 * r * M'' ∧ 4 * M'' < r * (B' ∩ Finset.Icc t'' (t'' + M'')).card) →
        ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N'' ∧ ∀ i : Fin k, a + i.val * d ∈ B'

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R2_H2_R2.H3 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R2_H2_R2_H3_R1
