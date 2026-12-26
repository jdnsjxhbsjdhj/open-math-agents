import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H2_R1_H2_R1

/-!
Split H2 at K₁ = 300.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1

open Filter Real

def H1 : Prop :=
  ∀ K₁ : ℕ, K₁ ≤ 300 → ∃ C : ℝ,
      ∀ k : ℕ,
      7 ≤ k →
      k ≤ K₁ →
      0 < C ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 5

def H2 : Prop :=
  ∀ K₁ : ℕ, 300 < K₁ → ∃ C : ℝ,
      ∀ k : ℕ,
      7 ≤ k →
      k ≤ K₁ →
      0 < C ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 5

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 K₁
  by_cases hle : K₁ ≤ 300
  · exact h1 K₁ hle
  · exact h2 K₁ (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1
