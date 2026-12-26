import OMAReductions.R_OeisA233549_conjecture_1_R1_H2_R1_H1_R1

/-!
Proof of `OeisA233549.conjecture_1.R1.H2.R1.H1.R1.H1`:
the domain `m ≤ 300` and `10000000 < 2 * m` is empty.
-/

theorem OMA.solution : OMA.R_OeisA233549_conjecture_1_R1_H2_R1_H1_R1.H1 := by
  intro m hle hgt
  omega
