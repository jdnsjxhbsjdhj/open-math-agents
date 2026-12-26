import OMAReductions.R_PartitionParity_zheng_odd_R2_H1_R1_H2_R1
import Mathlib

/-! The finite parity test at the seed discriminant `D = 23` already fails at
`n = 1`: the only divisor `m = 1` of `1` is coprime to `6` and contributes
`J(1 | 23) * p(1) = 1 * 1 = 1`, an odd coefficient, while the test range
`B = 12 * classNumber + 2` is at least `2` for any natural class number.
So the hypothesis of the finite test is contradictory and the implication
holds vacuously. Reduction credit: @josephabickel. -/

theorem OMA.solution : OMA.R_PartitionParity_zheng_odd_R2_H1_R1_H2_R1.H1 := by
  intro _ B C h
  have hB : 1 ≤ B := by omega
  have hC : C 1 = 1 := by
    norm_num [C, Nat.divisors_one, Nat.partitionNumber_one, jacobiSym.one_left]
  have hE : ¬ Even (C 1) := by rw [hC, Int.even_iff]; decide
  exact (hE (h 1 (by norm_num) hB)).elim
