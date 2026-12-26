import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H1_R1_H1_R1

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R1_H1_R1_H1_R1

open Filter

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∃ C : ℕ, ∀ᶠ s : ℕ in atTop,
    ∀ c : ℕ → Fin (2 ^ s), ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 (2 ^ (s ^ C)) ∧ c (a + i * d) = c a

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∃ C : ℕ, ∀ᶠ s : ℕ in atTop,
    ∀ c : ℕ → Fin (2 ^ s), ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 (2 ^ (s ^ C)) ∧ c (a + i * d) = c a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R1_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R1_H1_R1_H1_R1
