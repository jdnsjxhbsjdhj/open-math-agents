import OMAReductions.R_oeis_a274334_R1_H1_R2_H4_R1

/-!
# Proof of `oeis-a274334.R1.H1.R2.H4.R1.H1`

The hypothesis `H1` universally quantifies over natural numbers `p` satisfying both `p ≤ 300`
and `1000000 ≤ p`, which is vacuous by linear arithmetic (`omega`).
-/

theorem OMA.solution : OMA.R_oeis_a274334_R1_H1_R2_H4_R1.H1 := by
  intro p hle _ hge
  omega
