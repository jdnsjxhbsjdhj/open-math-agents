import OMAReductions.R_oeis_a282459_R1_H2_R1_H1_R1
import Mathlib

-- Throughout the interval the remainder lies between 19466110 and 19468108.
theorem OMA.solution : OMA.R_oeis_a282459_R1_H2_R1_H1_R1.H1 := by
  intro n hlo hhi
  have hdiv : (2 * n + 1) / 43730115 = 1571 :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  intro hmod _
  rw [Nat.mod_eq_sub_mul_div, hdiv] at hmod
  clear hdiv
  omega
