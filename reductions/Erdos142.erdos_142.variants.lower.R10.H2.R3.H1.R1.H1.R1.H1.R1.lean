import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H2_R3_H1_R1_H1_R1

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R3_H1_R1_H1_R1_H1_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → k % 2 = 1 →
    Summable (fun j : ℕ => (j : ℝ)^3 * r k (2^j) / (2 : ℝ)^j)

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → k % 2 = 1 →
    Summable (fun j : ℕ => (j : ℝ)^3 * r k (2^j) / (2 : ℝ)^j)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R3_H1_R1_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R3_H1_R1_H1_R1_H1_R1
