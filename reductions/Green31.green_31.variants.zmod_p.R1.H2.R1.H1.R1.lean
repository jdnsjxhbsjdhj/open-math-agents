import OMAReductions.R_Green31_green_31_variants_zmod_p_R1_H2_R1

/-!
Split H1 interval 0 < k at k = 300.
-/

namespace OMA.R_Green31_green_31_variants_zmod_p_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 300 → ∃ P : ℕ, ∀ p : ℕ, p.Prime → p % 4 = 1 → P ≤ p →
    ∃ T : Finset (ZMod p), IsSidon (T : Set (ZMod p)) ∧
      (k : ℤ) * ((p : ℤ) - (T.card : ℤ) ^ 2) ≤ (p : ℤ)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ P : ℕ, ∀ p : ℕ, p.Prime → p % 4 = 1 → P ≤ p →
    ∃ T : Finset (ZMod p), IsSidon (T : Set (ZMod p)) ∧
      (k : ℤ) * ((p : ℤ) - (T.card : ℤ) ^ 2) ≤ (p : ℤ)

theorem main : H1 → H2 → OMA.R_Green31_green_31_variants_zmod_p_R1_H2_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 300
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Green31_green_31_variants_zmod_p_R1_H2_R1_H1_R1
