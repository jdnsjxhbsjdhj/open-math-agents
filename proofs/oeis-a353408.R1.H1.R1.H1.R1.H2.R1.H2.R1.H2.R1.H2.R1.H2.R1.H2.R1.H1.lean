import OMAReductions.R_oeis_a353408_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `oeis-a353408.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`

We prove that for every natural number `N` with `1750 < N` and `N ≤ 1900`, there exists a prime
`q > N` such that `(11 + q) / 2` is also prime.

A single witness `q = 1931` suffices for all `N ≤ 1900`: `1931` is prime, `N < 1931` follows from
`N ≤ 1900`, and `(11 + 1931) / 2 = 971` is prime.
-/

theorem OMA.solution :
    OMA.R_oeis_a353408_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N _ hhi
  exact ⟨1931, by omega, by norm_num, by norm_num⟩
