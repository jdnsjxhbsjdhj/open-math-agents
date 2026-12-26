import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R3_H2_R2_H2_R2

/-!
Split H1 at k = 300.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R3_H2_R2_H2_R2_H1_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → Nat.Prime k → 3 ≤ k → ∃ C J : ℕ, ∀ j ≥ J, ∀ N : ℕ,
    2 ^ (j ^ C) ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    N < A.card * 2 ^ j → ¬ (A : Set ℕ).IsAPOfLengthFree k

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → Nat.Prime k → 3 ≤ k → ∃ C J : ℕ, ∀ j ≥ J, ∀ N : ℕ,
    2 ^ (j ^ C) ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    N < A.card * 2 ^ j → ¬ (A : Set ℕ).IsAPOfLengthFree k

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R3_H2_R2_H2_R2.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R3_H2_R2_H2_R2_H1_R1
