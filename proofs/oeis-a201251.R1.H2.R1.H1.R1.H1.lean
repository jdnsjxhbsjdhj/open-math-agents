import OMAReductions.R_oeis_a201251_R1_H2_R1_H1_R1

-- Credit: @ordinarybob

/-!
Proof of `OMA.R_oeis_a201251_R1_H2_R1_H1_R1.H1`.
The hypothesis is vacuous since `5639` is a prime septuplet start strictly between
`p ≤ 300` and `q ≥ 88799`.
-/

open OMA.S_oeis_a201251

theorem OMA.solution : OMA.R_oeis_a201251_R1_H2_R1_H1_R1.H1 := by
  intro p q hp _ _ _ hno hq
  exfalso
  refine hno 5639 (by omega) (by omega) ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
