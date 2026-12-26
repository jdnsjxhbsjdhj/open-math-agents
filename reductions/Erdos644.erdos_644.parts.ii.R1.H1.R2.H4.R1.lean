import OMAReductions.R_Erdos644_erdos_644_parts_ii_R1_H1_R2

/-!
Split H4 interval 7 ≤ r at r = 307.
-/

namespace OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R2_H4_R1

open Finset Filter Asymptotics

def H1 : Prop :=
  ∀ r : ℕ, 7 ≤ r → r ≤ 307 → ∃ L : ℝ, Tendsto
    (fun k : ℕ => ((Hypergraph.subfamilyTransversalBound k r 2).toNat : ℝ) / (k : ℝ)) atTop (nhds L)

def H2 : Prop :=
  ∀ r : ℕ, 307 < r → ∃ L : ℝ, Tendsto
    (fun k : ℕ => ((Hypergraph.subfamilyTransversalBound k r 2).toNat : ℝ) / (k : ℝ)) atTop (nhds L)

theorem main : H1 → H2 → OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R2.H4 := by
  intro h1 h2 r hlo
  by_cases hle : r ≤ 307
  · exact h1 r hlo hle
  · exact h2 r (by omega)

end OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R2_H4_R1
