import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R1_H1_R1_H1_R1

/-!
Split H1 interval 6 ≤ k at k = 306.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R1_H1_R1_H1_R1_H1_R1

open Filter Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R40

def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → k ≤ 306 → ∀ᶠ t : ℕ in atTop,
    ∀ c : ℕ → Fin (16 ^ t), ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 (4 ^ (2 ^ t)) ∧ c (a + i * d) = c a

def H2 : Prop :=
  ∀ k : ℕ, 306 < k → ∀ᶠ t : ℕ in atTop,
    ∀ c : ℕ → Fin (16 ^ t), ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 (4 ^ (2 ^ t)) ∧ c (a + i * d) = c a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 306
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R1_H1_R1_H1_R1_H1_R1
