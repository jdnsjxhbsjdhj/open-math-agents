import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R3_H2_R4

/-!
Split H3 interval 5 ≤ k at k = 305.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R3_H2_R4_H3_R1

open Erdos142 Real

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 305 → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ (m : ℕ) (S : Finset ℕ), 2 ≤ m → S ⊆ Finset.Icc 1 (3 ^ m) →
      (S : Set ℕ).IsAPOfLengthFree k →
      S.card < 2 * ((Finset.range (3 ^ m + 1) ×ˢ Finset.Icc 1 (3 ^ m)).filter
        (fun p => ∀ i : ℕ, i < k - 1 → p.1 + i * p.2 ∈ S)).card →
      (S.card : ℝ) ≤ C * (3 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)

def H2 : Prop :=
  ∀ k : ℕ, 305 < k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ (m : ℕ) (S : Finset ℕ), 2 ≤ m → S ⊆ Finset.Icc 1 (3 ^ m) →
      (S : Set ℕ).IsAPOfLengthFree k →
      S.card < 2 * ((Finset.range (3 ^ m + 1) ×ˢ Finset.Icc 1 (3 ^ m)).filter
        (fun p => ∀ i : ℕ, i < k - 1 → p.1 + i * p.2 ∈ S)).card →
      (S.card : ℝ) ≤ C * (3 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R3_H2_R4.H3 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 305
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R3_H2_R4_H3_R1
