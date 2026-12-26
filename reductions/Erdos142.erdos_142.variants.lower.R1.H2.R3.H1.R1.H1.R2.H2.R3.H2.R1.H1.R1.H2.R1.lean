import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1_H1_R1

/-!
Split tail 5 ≤ k at k = 305.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1_H1_R1_H2_R1

open Finset Real

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 305 → ∃ D : ℕ, 1 ≤ D ∧
    ∀ i n p : ℕ, 1 ≤ i → 2 * k < n → p.Prime → k * n < p → p ≤ 2 * k * n →
      ((i : ℝ) + 2) ^ D ≤ Real.log (n : ℝ) →
      ∀ B : Finset ℕ, B ⊆ Finset.range n → n ≤ 2 ^ i * B.card →
        (∀ t M : ℕ, n ≤ 2 * 2 ^ i * M → 2 ^ i * (B ∩ Finset.Icc t (t + M)).card ≤ 2 * M) →
        ∃ a d : ℕ, 0 < d ∧ ∀ j : Fin k, a + j.val * d ∈ B

/-- Main reduction bridge. -/

def H2 : Prop :=
  ∀ k : ℕ, 305 < k → ∃ D : ℕ, 1 ≤ D ∧
    ∀ i n p : ℕ, 1 ≤ i → 2 * k < n → p.Prime → k * n < p → p ≤ 2 * k * n →
      ((i : ℝ) + 2) ^ D ≤ Real.log (n : ℝ) →
      ∀ B : Finset ℕ, B ⊆ Finset.range n → n ≤ 2 ^ i * B.card →
        (∀ t M : ℕ, n ≤ 2 * 2 ^ i * M → 2 ^ i * (B ∩ Finset.Icc t (t + M)).card ≤ 2 * M) →
        ∃ a d : ℕ, 0 < d ∧ ∀ j : Fin k, a + j.val * d ∈ B

/-- Main reduction bridge. -/

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 305
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1_H1_R1_H2_R1
