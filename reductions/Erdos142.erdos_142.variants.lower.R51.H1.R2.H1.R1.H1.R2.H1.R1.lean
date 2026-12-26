import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H1_R2_H1_R1_H1_R2

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R2_H1_R1_H1_R2_H1_R1

open Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (∀ a d : ℕ, 0 < d → ∃ i < k, a + i * d ∉ A) →
      (A.card : ℝ) ≤ N * exp (-c * (log (N : ℝ)) ^ ε)

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (∀ a d : ℕ, 0 < d → ∃ i < k, a + i * d ∉ A) →
      (A.card : ℝ) ≤ N * exp (-c * (log (N : ℝ)) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R2_H1_R1_H1_R2.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R2_H1_R1_H1_R2_H1_R1
