import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R3

/-!
Split tail 5 ≤ k at k = 305.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R3_H2_R1

open Erdos142 Real

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 305 → ∃ A B c0 : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
      ∀ (N : ℕ) (S : Finset ℕ), 2 * k ^ 2 ≤ N → 50 ≤ N → S ⊆ Finset.Icc 1 N →
        (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
        2 * k * S.card ≤ (2 * k - 1) * N →
        Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
        ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
          (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
          (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
            (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 305 < k → ∃ A B c0 : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
      ∀ (N : ℕ) (S : Finset ℕ), 2 * k ^ 2 ≤ N → 50 ≤ N → S ⊆ Finset.Icc 1 N →
        (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
        2 * k * S.card ≤ (2 * k - 1) * N →
        Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
        ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
          (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
          (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
            (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R3.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 305
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R3_H2_R1
