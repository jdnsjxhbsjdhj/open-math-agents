import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R2_H1_R2

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R2_H1_R2_H1_R1

open Erdos142 Real

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → k % 3 = 0 → ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
    (r k (2 ^ (2 ^ m)) : ℝ) / (2 : ℝ) ^ (2 ^ m) * ((2 : ℝ) ^ m) ^ 3 ≤ C

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → k % 3 = 0 → ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
    (r k (2 ^ (2 ^ m)) : ℝ) / (2 : ℝ) ^ (2 ^ m) * ((2 : ℝ) ^ m) ^ 3 ≤ C

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R2_H1_R2.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R2_H1_R2_H1_R1
