import OMAReductions.R_opg_friendly_partitions_R2_H2_R1

/-!
Split tail 3 ≤ r at r = 303.
-/

namespace OMA.R_opg_friendly_partitions_R2_H2_R1_H2_R1

open Finset OMA.S_opg_friendly_partitions

def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r → r ≤ 303 → Odd r → r ≠ 7 →
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], N ≤ Fintype.card V → G.IsRegularOfDegree r →
      ∃ A : Finset V, IsFriendlyPartition G A

/-- Divide a large set into blocks of size r+1 and paired blocks of size r. -/

def H2 : Prop :=
  ∀ r : ℕ, 303 < r → Odd r → r ≠ 7 →
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], N ≤ Fintype.card V → G.IsRegularOfDegree r →
      ∃ A : Finset V, IsFriendlyPartition G A

/-- Divide a large set into blocks of size r+1 and paired blocks of size r. -/

theorem main : H1 → H2 → OMA.R_opg_friendly_partitions_R2_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases hle : r ≤ 303
  · exact h1 r hlo hle
  · exact h2 r (by omega)

end OMA.R_opg_friendly_partitions_R2_H2_R1_H2_R1
