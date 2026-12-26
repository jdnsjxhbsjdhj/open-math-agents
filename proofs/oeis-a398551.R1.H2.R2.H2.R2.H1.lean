import OMAReductions.R_oeis_a398551_R1_H2_R2_H2_R2

/-!
# Proof of `oeis-a398551.R1.H2.R2.H2.R2.H1`

The finite-range isolated-prime Goldbach statement `H1` (`628 < n ≤ 400000`, `Even n`) is
already proved as `OMA.R_oeis_a398551_R1_H2_R2_H2_R2.H1_holds` in the reduction module.
-/

theorem OMA.solution : OMA.R_oeis_a398551_R1_H2_R2_H2_R2.H1 :=
  OMA.R_oeis_a398551_R1_H2_R2_H2_R2.H1_holds
