import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1

/-!
Split tail 0 < d at d = 300.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1_H2_R1

open Set

def H1 : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ 300 → ∃ C : ℕ, ∀ j₀ : ℕ, 1 ≤ j₀ → ∃ K' ≥ j₀, ∀ S : Finset ℕ,
    (S : Set ℕ) ⊆ Set.Icc 1 (2 ^ K') → IsSidon (S : Set ℕ) →
    4 * ((S : Set ℕ) ∩ Icc 1 (2 ^ j₀)).ncard ^ 2 ≤ 2 ^ j₀ →
    C * 2 ^ j₀ < ((S : Set ℕ) ∩ Icc 1 (2 ^ j₀)).ncard ^ 2 * j₀ →
    ∃ j ∈ Finset.Icc j₀ K', d * ((S : Set ℕ) ∩ Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ 2 ^ j

def H2 : Prop :=
  ∀ d : ℕ, 300 < d → ∃ C : ℕ, ∀ j₀ : ℕ, 1 ≤ j₀ → ∃ K' ≥ j₀, ∀ S : Finset ℕ,
    (S : Set ℕ) ⊆ Set.Icc 1 (2 ^ K') → IsSidon (S : Set ℕ) →
    4 * ((S : Set ℕ) ∩ Icc 1 (2 ^ j₀)).ncard ^ 2 ≤ 2 ^ j₀ →
    C * 2 ^ j₀ < ((S : Set ℕ) ∩ Icc 1 (2 ^ j₀)).ncard ^ 2 * j₀ →
    ∃ j ∈ Finset.Icc j₀ K', d * ((S : Set ℕ) ∩ Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ 2 ^ j

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1.H2 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 300
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1_H2_R1
