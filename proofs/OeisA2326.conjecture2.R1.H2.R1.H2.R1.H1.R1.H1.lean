import OMAReductions.R_OeisA2326_conjecture2_R1_H2_R1_H2_R1_H1_R1

/-!
# Proof of `OeisA2326.conjecture2.R1.H2.R1.H2.R1.H1.R1.H1`

Vacuous: `p ≤ 300` and `1000000 ≤ p` are contradictory.
-/

theorem OMA.solution : OMA.R_OeisA2326_conjecture2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro p hle _ hge _ _
  omega
