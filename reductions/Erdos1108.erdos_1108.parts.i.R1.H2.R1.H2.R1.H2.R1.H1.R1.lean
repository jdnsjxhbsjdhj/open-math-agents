import OMAReductions.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H2_R1_H2_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset
open FactorialLift Finset

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → (p = 5 ∨ p = 7) →
    Set.Finite {m : ℕ | 10^15 ≤ m ∧ 2 ∣ m ∧ m^p % 24 = 8 ∧
      ∀ j : ℕ, 4 ≤ j → m^p / j.factorial % (j+1) ≤ 1}

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → (p = 5 ∨ p = 7) →
    Set.Finite {m : ℕ | 10^15 ≤ m ∧ 2 ∣ m ∧ m^p % 24 = 8 ∧
      ∀ j : ℕ, 4 ≤ j → m^p / j.factorial % (j+1) ≤ 1}

theorem main : H1 → H2 → OMA.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H2_R1_H2_R1_H1_R1
