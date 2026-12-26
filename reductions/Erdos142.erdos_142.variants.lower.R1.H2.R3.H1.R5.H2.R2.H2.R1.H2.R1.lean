import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2_H2_R1

/-!
Split tail 4 ≤ k at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2_H2_R1_H2_R1

open Erdos142 Finset Real
open scoped Classical
open OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2 hiding H1 H2 main

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → ∃ γ ε : ℝ, 0 < γ ∧ 0 < ε ∧ ε < 1 ∧ ∃ N₀ : ℕ,
    ∀ n : ℕ, N₀ ≤ n →
      let N := (2 * n) ^ k
      let r := 2 ^ (k - 2) * n ^ (k - 1)
      ((((Finset.Icc 1 N).powersetCard r).filter
        (fun S : Finset ℕ => ((k : ℕ∞) ≤ 1 ∨ ¬ ∃ a₇ d₇ : ℕ, 0 < d₇ ∧ ∀ i₇ : ℕ, (i₇ : ℕ∞) < (k : ℕ∞) → a₇ + i₇ * d₇ ∈ (S : Set ℕ)))).card : ℝ) ≤
        Real.exp (-γ * (r : ℝ) * Real.log (n : ℝ) ^ ε) * (N.choose r : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → ∃ γ ε : ℝ, 0 < γ ∧ 0 < ε ∧ ε < 1 ∧ ∃ N₀ : ℕ,
    ∀ n : ℕ, N₀ ≤ n →
      let N := (2 * n) ^ k
      let r := 2 ^ (k - 2) * n ^ (k - 1)
      ((((Finset.Icc 1 N).powersetCard r).filter
        (fun S : Finset ℕ => ((k : ℕ∞) ≤ 1 ∨ ¬ ∃ a₇ d₇ : ℕ, 0 < d₇ ∧ ∀ i₇ : ℕ, (i₇ : ℕ∞) < (k : ℕ∞) → a₇ + i₇ * d₇ ∈ (S : Set ℕ)))).card : ℝ) ≤
        Real.exp (-γ * (r : ℝ) * Real.log (n : ℝ) ^ ε) * (N.choose r : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2_H2_R1_H2_R1
