import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2_H1_R2

/-!
Split H1 interval 4 ≤ k at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2_H1_R2_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → k % 2 = 0 → ∃ c : ℝ, 0 < c ∧
    ∀ m r : ℕ, (r : ℝ) < c * ((m : ℝ) + 1) ^ 5 →
    ∀ col : ℕ → ℕ, (∀ x < 2 ^ m, col x < r) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d < 2 ^ m ∧ col (a + i * d) = col a

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → k % 2 = 0 → ∃ c : ℝ, 0 < c ∧
    ∀ m r : ℕ, (r : ℝ) < c * ((m : ℝ) + 1) ^ 5 →
    ∀ col : ℕ → ℕ, (∀ x < 2 ^ m, col x < r) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d < 2 ^ m ∧ col (a + i * d) = col a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2_H1_R2.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2_H1_R2_H1_R1
