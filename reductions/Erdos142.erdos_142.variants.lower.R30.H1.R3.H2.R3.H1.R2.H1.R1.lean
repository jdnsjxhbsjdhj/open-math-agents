import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R3_H1_R2

/-!
Split H1 interval 2 ≤ m at m = 302.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R3_H1_R2_H1_R1

open Erdos142

def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ≤ 302 → ∃ C : ℝ, ∀ j : ℕ,
    (r (2 ^ m) (2 ^ (j + 1)) : ℝ) / (2 : ℝ) ^ j ≤
      C / ((j : ℝ) + 1) ^ 3

def H2 : Prop :=
  ∀ m : ℕ, 302 < m → ∃ C : ℝ, ∀ j : ℕ,
    (r (2 ^ m) (2 ^ (j + 1)) : ℝ) / (2 : ℝ) ^ j ≤
      C / ((j : ℝ) + 1) ^ 3

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R3_H1_R2.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 302
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R3_H1_R2_H1_R1
