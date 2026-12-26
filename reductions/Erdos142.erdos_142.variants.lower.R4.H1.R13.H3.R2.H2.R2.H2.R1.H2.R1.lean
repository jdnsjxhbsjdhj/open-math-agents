import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R2_H2_R1

/-!
Split tail 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R2_H2_R1_H2_R1

open Erdos142 Filter

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      E.card ≤ ⌊C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * δ)⌋₊

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      E.card ≤ ⌊C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * δ)⌋₊

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R2_H2_R1_H2_R1
