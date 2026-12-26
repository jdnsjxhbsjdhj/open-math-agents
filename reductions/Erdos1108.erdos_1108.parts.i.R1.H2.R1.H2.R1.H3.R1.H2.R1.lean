import OMAReductions.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H2_R1_H3_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H2_R1_H3_R1_H2_R1

open Finset
open FactorialMin Finset

def H1 : Prop :=
  ∀ p k : ℕ, p ≤ 300 → p.Prime → 3 ≤ p → 100000 < k →
    (∀ q t : ℕ, q.Prime → q ∣ k+t+1 → 2*t.factorial ≤ q →
      ¬ p ∣ padicValNat q k.factorial → t = 1) →
    {m : ℕ | m^p % (k+1).factorial = k.factorial ∧
      (∀ j : ℕ, k < j → m^p / j.factorial % (j+1) ≤ 1) ∧
      (∀ q : ℕ, q.Prime → q ∣ k+2 → ¬ p ∣ padicValNat q k.factorial →
        m^p / (k+1).factorial % (k+2) = 1)}.Finite

def H2 : Prop :=
  ∀ p k : ℕ, 300 < p → p.Prime → 3 ≤ p → 100000 < k →
    (∀ q t : ℕ, q.Prime → q ∣ k+t+1 → 2*t.factorial ≤ q →
      ¬ p ∣ padicValNat q k.factorial → t = 1) →
    {m : ℕ | m^p % (k+1).factorial = k.factorial ∧
      (∀ j : ℕ, k < j → m^p / j.factorial % (j+1) ≤ 1) ∧
      (∀ q : ℕ, q.Prime → q ∣ k+2 → ¬ p ∣ padicValNat q k.factorial →
        m^p / (k+1).factorial % (k+2) = 1)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 p k
  by_cases hle : p ≤ 300
  · exact h1 p k hle
  · exact h2 p k (by omega)

end OMA.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H2_R1_H3_R1_H2_R1
