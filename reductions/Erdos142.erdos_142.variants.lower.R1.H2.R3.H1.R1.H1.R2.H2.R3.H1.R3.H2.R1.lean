import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R3

/-!
Split tail 5 ≤ k at k = 305.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R3_H2_R1

open Finset Real

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 305 → ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
    ∀ N r : ℕ, 2 ≤ r → 4 * k * r ^ 2 < N → K * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N : ℝ) →
      ∀ A : Finset ℕ, A ⊆ Finset.range N → N ≤ r * A.card →
        (∀ t M : ℕ, N ≤ 2 * r * M → r * (A ∩ Finset.Icc t (t + M)).card ≤ 2 * M) →
        (∃ h₀ ∈ Finset.Icc 1 (N - 1), N ≤ 4 * r ^ 2 * (A.filter (fun x => x + h₀ ∈ A)).card) →
        ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧ ∀ i : Fin k, a + i.val * d ∈ A

/-- Main reduction bridge. -/

def H2 : Prop :=
  ∀ k : ℕ, 305 < k → ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
    ∀ N r : ℕ, 2 ≤ r → 4 * k * r ^ 2 < N → K * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N : ℝ) →
      ∀ A : Finset ℕ, A ⊆ Finset.range N → N ≤ r * A.card →
        (∀ t M : ℕ, N ≤ 2 * r * M → r * (A ∩ Finset.Icc t (t + M)).card ≤ 2 * M) →
        (∃ h₀ ∈ Finset.Icc 1 (N - 1), N ≤ 4 * r ^ 2 * (A.filter (fun x => x + h₀ ∈ A)).card) →
        ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧ ∀ i : Fin k, a + i.val * d ∈ A

/-- Main reduction bridge. -/

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R3.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 305
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R3_H2_R1
