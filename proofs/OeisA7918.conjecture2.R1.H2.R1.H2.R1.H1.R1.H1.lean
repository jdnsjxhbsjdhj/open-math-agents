import OMAReductions.R_OeisA7918_conjecture2_R1_H2_R1_H2_R1_H1_R1

/-!
Proof of `OMA.R_OeisA7918_conjecture2_R1_H2_R1_H2_R1_H1_R1.H1`.

The hypotheses `p ≤ 300` and `3000 < p` are contradictory, so the statement holds vacuously.
-/

theorem OMA.solution : OMA.R_OeisA7918_conjecture2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro p hle _ _ _ hgt _
  omega
