import OMAReductions.R_oeis_a338790_R1_H2_R1_H1_R1

-- Step oeis-a338790.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a338790.R1.H2.R1.H1.R1
-- Credit: @survexman
-- Every n = 4k with 0 < k ≤ 75 has rad(n)^2 ≠ sigma(n); checked case by case
-- (prime factors via the primeFactorsList simproc, divisor sums by decide).

theorem OMA.solution : OMA.R_oeis_a338790_R1_H2_R1_H1_R1.H1 := by
  intro n hn hle h4 _ _
  obtain ⟨k, rfl⟩ := h4
  have hk : 0 < k := by omega
  have hk75 : k ≤ 75 := by omega
  interval_cases k <;>
    simp [OMA.S_oeis_a338790.rad, Nat.primeFactors, ArithmeticFunction.sigma_one_apply] <;>
    decide
