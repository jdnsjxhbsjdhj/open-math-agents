import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R1_H1_R1

/-!
Split H1 interval 5 ≤ k at k = 305.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R1_H1_R1_H1_R1

open Erdos142 Filter Real Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R3 (apFree_iff)

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 305 → ∀ δ : ℝ, 0 < δ → ∀ᶠ p : ℕ in Filter.atTop, p.Prime →
    ∀ E : Finset (ZMod p), δ * (p : ℝ) ≤ (E.card : ℝ) →
      ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E

def H2 : Prop :=
  ∀ k : ℕ, 305 < k → ∀ δ : ℝ, 0 < δ → ∀ᶠ p : ℕ in Filter.atTop, p.Prime →
    ∀ E : Finset (ZMod p), δ * (p : ℝ) ≤ (E.card : ℝ) →
      ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 305
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R1_H1_R1_H1_R1
