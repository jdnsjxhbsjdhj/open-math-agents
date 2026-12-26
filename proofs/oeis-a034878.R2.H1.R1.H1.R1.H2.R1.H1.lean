import OMAReductions.R_oeis_a034878_R2_H1_R1_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a034878_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro k hsmall hlarge
  exact (by decide : ¬ (10 : ℕ) ^ 12 < 300) (lt_of_lt_of_le hlarge hsmall) |>.elim
