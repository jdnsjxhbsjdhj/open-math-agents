import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R1

/-!
Split tail 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R1_H2_R1

open Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → 5 ∣ k → ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) →
      (((A ×ˢ Finset.Icc 1 N).filter fun p =>
        p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A).card : ℝ) ≤
        (N : ℝ)^2 / exp (log (N : ℝ) ^ γ)

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → 5 ∣ k → ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) →
      (((A ×ˢ Finset.Icc 1 N).filter fun p =>
        p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A).card : ℝ) ≤
        (N : ℝ)^2 / exp (log (N : ℝ) ^ γ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R1_H2_R1
