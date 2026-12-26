import OMAReductions.R_oeis_a253647_R1_H2_R1_H1_R1

/-!
Source https://oeis.org/A253647
In this branch the cutoff 300 exceeds the upper bound 100 on the residue.
-/

theorem OMA.solution : OMA.R_oeis_a253647_R1_H2_R1_H1_R1.H2 := by
  intro r hr hl
  exact False.elim ((hr.trans hl).not_ge (by decide))
