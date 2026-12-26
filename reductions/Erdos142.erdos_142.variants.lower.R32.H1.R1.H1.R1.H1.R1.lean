import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R1_H1_R1

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R1_H1_R1_H1_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → 5 ∣ k → ∃ C J : ℕ, ∀ j ≥ J, ∀ N : ℕ,
    2 ^ (j ^ C) ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    N < A.card * 2 ^ j → ¬ (A : Set ℕ).IsAPOfLengthFree k

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → 5 ∣ k → ∃ C J : ℕ, ∀ j ≥ J, ∀ N : ℕ,
    2 ^ (j ^ C) ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    N < A.card * 2 ^ j → ¬ (A : Set ℕ).IsAPOfLengthFree k

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R1_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R1_H1_R1_H1_R1
