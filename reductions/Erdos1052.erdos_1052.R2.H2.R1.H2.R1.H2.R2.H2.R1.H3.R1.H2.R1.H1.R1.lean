import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → p % 3 = 1 → p ≤ 3

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → p % 3 = 1 → p ≤ 3

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H1_R1
