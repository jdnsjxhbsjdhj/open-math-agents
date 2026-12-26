import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R2_H2_R2_H2_R2

/-!
Split tail 4 ≤ k at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R2_H2_R2_H2_R2_H2_R1

open Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → (k % 3 = 1 ∨ k % 3 = 2) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ A : Finset ℕ, A ⊆ Finset.range N →
        C * (N : ℝ) < (A.card : ℝ) * log (N : ℝ) ^ 3 →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → (k % 3 = 1 ∨ k % 3 = 2) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ A : Finset ℕ, A ⊆ Finset.range N →
        C * (N : ℝ) < (A.card : ℝ) * log (N : ℝ) ^ 3 →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R2_H2_R2_H2_R2.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R2_H2_R2_H2_R2_H2_R1
