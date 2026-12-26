import OMAReductions.R_Erdos288_erdos_288_variants_k_intervals_R3

/-!
Split H3 interval 0 < k at k = 300.
-/

namespace OMA.R_Erdos288_erdos_288_variants_k_intervals_R3_H3_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 300 → Set.Finite { I : Fin k → ℕ+ × ℕ+ |
    (∀ j, (I j).1 ≤ (I j).2) ∧ (∃ j, (I j).1 < (I j).2) ∧
      ∃ n : ℕ+, (∑ j : Fin k, ∑ m ∈ Set.Icc (I j).1 (I j).2, (m⁻¹ : ℚ)) = n }

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → Set.Finite { I : Fin k → ℕ+ × ℕ+ |
    (∀ j, (I j).1 ≤ (I j).2) ∧ (∃ j, (I j).1 < (I j).2) ∧
      ∃ n : ℕ+, (∑ j : Fin k, ∑ m ∈ Set.Icc (I j).1 (I j).2, (m⁻¹ : ℚ)) = n }

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_variants_k_intervals_R3.H3 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 300
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos288_erdos_288_variants_k_intervals_R3_H3_R1
