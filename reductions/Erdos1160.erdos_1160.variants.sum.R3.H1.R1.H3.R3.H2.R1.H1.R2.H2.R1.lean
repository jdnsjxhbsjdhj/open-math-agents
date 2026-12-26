import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1_H1_R2

/-!
Split H2 at s = 300.
-/

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1_H1_R2_H2_R1

open Erdos1160 CategoryTheory Finset

def H1 : Prop :=
  ∀ s : ℕ, s ≤ 300 → Nat.card ({z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = s} //
      IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}) ≤ 2

def H2 : Prop :=
  ∀ s : ℕ, 300 < s → Nat.card ({z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = s} //
      IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}) ≤ 2

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1_H1_R2.H2 := by
  intro h1 h2 s
  by_cases hle : s ≤ 300
  · exact h1 s hle
  · exact h2 s (by omega)

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1_H1_R2_H2_R1
