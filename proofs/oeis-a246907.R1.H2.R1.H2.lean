import OMAReductions.R_oeis_a246907_R1_H2_R1

open ArithmeticFunction

/-- For `m ≥ 2` the divisors `1` and `m` give `σ(m) ≥ m + 1`. If `σ(n) ≥ 2n` then `N = n + σ(n) ≥ 3n`,
so `σ(N) ≥ N + 1 > 3n`. -/
theorem OMA.solution : OMA.R_oeis_a246907_R1_H2_R1.H2 := by
  intro n hn _ hdef
  have h := OMA.R_oeis_a246907_R1_H2_R1.succ_le_sigma (n := n + sigma 1 n) (by omega)
  omega
