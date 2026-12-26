import OMAReductions.R_oeis_a069482_R1_H2_R1
import Mathlib

open OMA.S_oeis_a069482

theorem OMA.solution : OMA.R_oeis_a069482_R1_H2_R1.H1 := by
  intro n hn
  have hlt : prime n < prime (n + 1) := by
    unfold prime
    exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).2 (by omega)
  have hpos1 : prime (n + 1) - prime n ≠ 0 := by omega
  have hpos2 : prime (n + 1) + prime n ≠ 0 := by omega
  have hfac : a n = (prime (n + 1) - prime n) * (prime (n + 1) + prime n) := by
    unfold a
    rw [Nat.sq_sub_sq, mul_comm]
  unfold sopfr
  rw [hfac, (Nat.perm_primeFactorsList_mul hpos1 hpos2).sum_eq, List.sum_append]
