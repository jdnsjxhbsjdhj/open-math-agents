import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1_H1_R2

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1_H1_R2_H1_R1

open Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → (k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2) →
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ M : ℕ in atTop,
      ∀ B : Finset ℕ, B ⊆ Finset.range M →
        (∀ a t : ℕ, 0 < t → ∃ i < k, a + i * t ∉ B) →
        5 * (B.card : ℝ) * log (M : ℝ) ^ (2 + η) < M

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → (k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2) →
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ M : ℕ in atTop,
      ∀ B : Finset ℕ, B ⊆ Finset.range M →
        (∀ a t : ℕ, 0 < t → ∃ i < k, a + i * t ∉ B) →
        5 * (B.card : ℝ) * log (M : ℝ) ^ (2 + η) < M

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1_H1_R2.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1_H1_R2_H1_R1
