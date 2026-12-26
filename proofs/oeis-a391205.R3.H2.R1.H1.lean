import OMAReductions.R_oeis_a391205_R3_H2_R1

/-!
Proof of `oeis-a391205.R3.H2.R1.H1`.

The hypotheses `m ≤ 300` and `10 ^ 8 ≤ m` are contradictory, so `H1` holds vacuously.
-/

theorem OMA.solution : OMA.R_oeis_a391205_R3_H2_R1.H1 := by
  intro m h1 h2
  omega
