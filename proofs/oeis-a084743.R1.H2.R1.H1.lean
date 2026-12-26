import OMAReductions.R_oeis_a084743_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a084743_R1_H2_R1.H1 := by
  intro n hn
  exact ⟨OMA.R_oeis_a084743_R1.prime_witness_conditions (by omega) (by decide),
         OMA.R_oeis_a084743_R1.prime_witness_conditions (by omega) (by decide)⟩
