import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1

/-!
Split H1 interval 6 ≤ k at k = 306.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1

open Erdos142 Real

def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → k ≤ 306 → ∃ (C c : ℝ) (D : ℕ), 0 < C ∧ 0 < c ∧ 0 < D ∧
    ∀ N : ℕ, 2 ≤ N → (r k N : ℝ) ≤ C * (N : ℝ) * exp (-c * log (N : ℝ) ^ (1 / (D : ℝ)))

def H2 : Prop :=
  ∀ k : ℕ, 306 < k → ∃ (C c : ℝ) (D : ℕ), 0 < C ∧ 0 < c ∧ 0 < D ∧
    ∀ N : ℕ, 2 ≤ N → (r k N : ℝ) ≤ C * (N : ℝ) * exp (-c * log (N : ℝ) ^ (1 / (D : ℝ)))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 306
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1
