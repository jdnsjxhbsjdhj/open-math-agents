import OMAReductions.R_oeis_a282459_R1_H1_R1_H1_R1
import Mathlib

-- Throughout the interval the remainder lies between 150656455 and 150658453.
theorem OMA.solution : OMA.R_oeis_a282459_R1_H1_R1_H1_R1.H1 := by
  intro n hlo hhi
  have hdiv : (2 * n + 1) / 306110805 = 224 :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  intro hmod
  rw [Nat.mod_eq_sub_mul_div, hdiv] at hmod
  clear hdiv
  omega
