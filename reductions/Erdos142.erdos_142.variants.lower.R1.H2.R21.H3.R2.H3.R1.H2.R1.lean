import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R2_H3_R1

/-!
Split tail 4 ≤ k at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R2_H3_R1_H2_R1

open Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → ∀ᶠ N : ℕ in atTop, ∀ r : ℕ,
    (r : ℝ) ≤ (Real.log N) ^ 4 → ∀ c : ℕ → Fin r,
    ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧
      ∀ i < k, c (a + i * d) = c a

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → ∀ᶠ N : ℕ in atTop, ∀ r : ℕ,
    (r : ℝ) ≤ (Real.log N) ^ 4 → ∀ c : ℕ → Fin r,
    ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧
      ∀ i < k, c (a + i * d) = c a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R2_H3_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R2_H3_R1_H2_R1
