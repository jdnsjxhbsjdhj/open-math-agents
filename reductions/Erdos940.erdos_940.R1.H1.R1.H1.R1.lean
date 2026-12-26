import OMAReductions.R_Erdos940_erdos_940_R1_H1_R1

/-!
Split H1 (degree ≥ 3) at degree = 303.
-/

namespace OMA.R_Erdos940_erdos_940_R1_H1_R1_H1_R1

open Filter
open scoped BigOperators Topology Classical

def H1 : Prop :=
  ∀ degree : ℕ, degree ≥ 3 → degree ≤ 303 → {value : ℕ | {roots : Fin degree → ℕ |
    Monotone roots ∧ ∑ index, (roots index) ^ degree = value}.ncard = 1}.HasDensity 0

def H2 : Prop :=
  ∀ degree : ℕ, 303 < degree → {value : ℕ | {roots : Fin degree → ℕ |
    Monotone roots ∧ ∑ index, (roots index) ^ degree = value}.ncard = 1}.HasDensity 0

theorem main : H1 → H2 → OMA.R_Erdos940_erdos_940_R1_H1_R1.H1 := by
  intro h1 h2 degree hlo
  by_cases hle : degree ≤ 303
  · exact h1 degree hlo hle
  · exact h2 degree (by omega)

end OMA.R_Erdos940_erdos_940_R1_H1_R1_H1_R1
