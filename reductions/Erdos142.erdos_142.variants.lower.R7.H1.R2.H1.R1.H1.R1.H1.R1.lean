import OMAReductions.R_Erdos142_erdos_142_variants_lower_R7_H1_R2_H1_R1_H1_R1

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R2_H1_R1_H1_R1_H1_R1

open Erdos142 Real

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∃ B b : ℝ, 0 < B ∧ 1 < b ∧ ∀ m J : ℕ,
    (∑ j ∈ Finset.range (J + 1), (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j *
      exp ((m : ℝ) * log (j + 1 : ℝ))) ≤ exp (B * (m + 1 : ℝ) ^ b)

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∃ B b : ℝ, 0 < B ∧ 1 < b ∧ ∀ m J : ℕ,
    (∑ j ∈ Finset.range (J + 1), (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j *
      exp ((m : ℝ) * log (j + 1 : ℝ))) ≤ exp (B * (m + 1 : ℝ) ^ b)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R2_H1_R1_H1_R1_H1_R1
