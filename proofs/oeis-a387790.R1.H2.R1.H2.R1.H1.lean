import OMAReductions.R_oeis_a387790_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a387790_R1_H2_R1_H2_R1.H1 := by
  intro n t q hn ht hne hq1 hq2 hmod
  have hnq : n < q := by omega
  have hmod_n : n % q = n := Nat.mod_eq_of_lt hnq
  have hmod_t : t % q = n := hmod.trans hmod_n
  have hdiv_lt : t / q < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hdiv_eq : t = q * (t / q) + t % q := (Nat.div_add_mod t q).symm
  have hne0 : t / q ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_add] at hdiv_eq
    exact hne (hdiv_eq.trans hmod_t)
  have hdiv1 : t / q = 1 := le_antisymm (Nat.lt_succ_iff.mp hdiv_lt) (Nat.pos_of_ne_zero hne0)
  rw [hdiv1, mul_one, hmod_t] at hdiv_eq
  omega
