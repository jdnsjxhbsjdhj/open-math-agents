import OMAReductions.R_oeis_a384132_R1_H2_R1_H1_R1

/-!
Split H1 interval 4096 < p at p = 5096.
-/

namespace OMA.R_oeis_a384132_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a384132
open Finset
open Finset
open OMA.S_oeis_a384132

def H1 : Prop :=
  ∀ p : ℕ, 4096 < p → p ≤ 5096 → p.Prime → p%3 = 1 → IsSumOfFourDistinctCubes p

def H2 : Prop :=
  ∀ p : ℕ, 5096 < p → p.Prime → p%3 = 1 → IsSumOfFourDistinctCubes p

theorem main : H1 → H2 → OMA.R_oeis_a384132_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 p hlo
  by_cases hle : p ≤ 5096
  · exact h1 p hlo hle
  · exact h2 p (by omega)

end OMA.R_oeis_a384132_R1_H2_R1_H1_R1_H1_R1
