import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2_H1_R2

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2_H1_R2_H1_R1

open Real

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∃ C c e : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 < e ∧
    ∀ N : ℕ, 2 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (A : Set ℕ).IsAPOfLengthFree k →
      (A.card : ℝ) ≤ C * (N : ℝ) * exp (-(c * (log N) ^ e))

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∃ C c e : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 < e ∧
    ∀ N : ℕ, 2 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (A : Set ℕ).IsAPOfLengthFree k →
      (A.card : ℝ) ≤ C * (N : ℝ) * exp (-(c * (log N) ^ e))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2_H1_R2.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2_H1_R2_H1_R1
