import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48_H1_R2_H1_R1_H1_R1

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R2_H1_R1_H1_R1_H1_R1

open Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∀ᶠ j : ℕ in atTop, ∀ A ⊆ Finset.range (2 ^ j),
    (∀ a d : ℕ, 0 < d → ¬ ∀ i : Fin k, a + i.val * d ∈ A) →
    (A.card : ℝ) * (3 * (log ((2 : ℝ) ^ (j + 1))) ^ 4) < (2 : ℝ) ^ j

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∀ᶠ j : ℕ in atTop, ∀ A ⊆ Finset.range (2 ^ j),
    (∀ a d : ℕ, 0 < d → ¬ ∀ i : Fin k, a + i.val * d ∈ A) →
    (A.card : ℝ) * (3 * (log ((2 : ℝ) ^ (j + 1))) ^ 4) < (2 : ℝ) ^ j

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R2_H1_R1_H1_R1_H1_R1
