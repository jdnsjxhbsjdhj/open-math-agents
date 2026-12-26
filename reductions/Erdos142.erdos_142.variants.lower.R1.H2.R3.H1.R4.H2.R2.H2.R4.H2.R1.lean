import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R2_H2_R4

/-!
Split H2 at K = 300.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R2_H2_R4_H2_R1

open Erdos142 Real

def H1 : Prop :=
  ∀ K : ℕ, K ≤ 300 → ∃ k : ℕ, K ≤ k ∧ 5 ≤ k ∧
    ∃ A B c0 : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧ c0 ≤ 1 / 12 ∧
      ∀ (N : ℕ) (S : Finset ℕ), 6 * k ^ 2 ≤ N → S ⊆ Finset.Icc 1 N →
        (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
        2 * k * S.card ≤ (2 * k - 1) * N →
        Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
        (∀ t < 3, (((Finset.Icc 1 (N / 3)).filter (fun j => t * (N / 3) + j ∈ S)).card : ℝ) <
          (1 + c0) * ((S.card : ℝ) / N) * ((N / 3 : ℕ) : ℝ)) →
        (∀ t < 3, (1 - 2 * c0) * ((S.card : ℝ) / N) * ((N / 3 : ℕ) : ℝ) - 2 ≤
          (((Finset.Icc 1 (N / 3)).filter (fun j => t * (N / 3) + j ∈ S)).card : ℝ)) →
        (∀ r < 3, (((Finset.Icc 1 ((N - r) / 3)).filter (fun j => r + 3 * j ∈ S)).card : ℝ) <
          (1 + c0) * ((S.card : ℝ) / N) * (((N - r) / 3 : ℕ) : ℝ)) →
        (∀ r < 3, (1 - 3 * c0) * ((S.card : ℝ) / N) * (((N - r) / 3 : ℕ) : ℝ) - 2 ≤
          (((Finset.Icc 1 ((N - r) / 3)).filter (fun j => r + 3 * j ∈ S)).card : ℝ)) →
        ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
          (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
          (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
            (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

def H2 : Prop :=
  ∀ K : ℕ, 300 < K → ∃ k : ℕ, K ≤ k ∧ 5 ≤ k ∧
    ∃ A B c0 : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧ c0 ≤ 1 / 12 ∧
      ∀ (N : ℕ) (S : Finset ℕ), 6 * k ^ 2 ≤ N → S ⊆ Finset.Icc 1 N →
        (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
        2 * k * S.card ≤ (2 * k - 1) * N →
        Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
        (∀ t < 3, (((Finset.Icc 1 (N / 3)).filter (fun j => t * (N / 3) + j ∈ S)).card : ℝ) <
          (1 + c0) * ((S.card : ℝ) / N) * ((N / 3 : ℕ) : ℝ)) →
        (∀ t < 3, (1 - 2 * c0) * ((S.card : ℝ) / N) * ((N / 3 : ℕ) : ℝ) - 2 ≤
          (((Finset.Icc 1 (N / 3)).filter (fun j => t * (N / 3) + j ∈ S)).card : ℝ)) →
        (∀ r < 3, (((Finset.Icc 1 ((N - r) / 3)).filter (fun j => r + 3 * j ∈ S)).card : ℝ) <
          (1 + c0) * ((S.card : ℝ) / N) * (((N - r) / 3 : ℕ) : ℝ)) →
        (∀ r < 3, (1 - 3 * c0) * ((S.card : ℝ) / N) * (((N - r) / 3 : ℕ) : ℝ) - 2 ≤
          (((Finset.Icc 1 ((N - r) / 3)).filter (fun j => r + 3 * j ∈ S)).card : ℝ)) →
        ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
          (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
          (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
            (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R2_H2_R4.H2 := by
  intro h1 h2 K
  by_cases hle : K ≤ 300
  · exact h1 K hle
  · exact h2 K (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R2_H2_R4_H2_R1
