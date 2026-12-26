import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1

/-!
Split H2 at K₁ = 300.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1

open Filter Real

def H1 : Prop :=
  ∀ K₁ : ℕ, K₁ ≤ 300 → ∃ C c ε : ℝ,
      ∀ k : ℕ,
      5 ≤ k →
      k ≤ K₁ →
      0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ᶠ M : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 M →
      C * (M : ℝ) * Real.exp (-c * Real.log (M : ℝ) ^ ε) < (S.card : ℝ) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

def H2 : Prop :=
  ∀ K₁ : ℕ, 300 < K₁ → ∃ C c ε : ℝ,
      ∀ k : ℕ,
      5 ≤ k →
      k ≤ K₁ →
      0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ᶠ M : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 M →
      C * (M : ℝ) * Real.exp (-c * Real.log (M : ℝ) ^ ε) < (S.card : ℝ) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 K₁
  by_cases hle : K₁ ≤ 300
  · exact h1 K₁ hle
  · exact h2 K₁ (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1
