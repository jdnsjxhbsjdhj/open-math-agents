import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R2_H1_R2

/-!
Split tail 11 ≤ k at k = 311.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R2_H1_R2_H2_R1

open Finset Real

def H1 : Prop :=
  ∀ k : ℕ, 11 ≤ k → k ≤ 311 → ∃ D : ℝ, 0 < D ∧ ∀ M : ℕ, 0 < M →
    ∀ B : Finset ℕ, B ⊆ Icc 1 M → (B : Set ℕ).IsAPOfLengthFree k →
      (∀ m : ℕ, 2 ≤ m → m < M → ∀ a : ℕ,
        ((B ∩ Icc (a + 1) (a + m)).card : ℝ) * (log (m : ℝ)) ^ 3 * M ≤
          (B.card : ℝ) * (log (M : ℝ)) ^ 3 * m) →
      (B.card : ℝ) * (log (M : ℝ)) ^ 3 ≤ D * M

def H2 : Prop :=
  ∀ k : ℕ, 311 < k → ∃ D : ℝ, 0 < D ∧ ∀ M : ℕ, 0 < M →
    ∀ B : Finset ℕ, B ⊆ Icc 1 M → (B : Set ℕ).IsAPOfLengthFree k →
      (∀ m : ℕ, 2 ≤ m → m < M → ∀ a : ℕ,
        ((B ∩ Icc (a + 1) (a + m)).card : ℝ) * (log (m : ℝ)) ^ 3 * M ≤
          (B.card : ℝ) * (log (M : ℝ)) ^ 3 * m) →
      (B.card : ℝ) * (log (M : ℝ)) ^ 3 ≤ D * M

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R2_H1_R2.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 311
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R2_H1_R2_H2_R1
