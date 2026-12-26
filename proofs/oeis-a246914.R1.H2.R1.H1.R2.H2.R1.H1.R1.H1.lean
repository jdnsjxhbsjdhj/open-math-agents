import OMAReductions.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1_H1_R1
import Mathlib

-- The product of the distinct primes divides the number, even with repeated factors.
theorem OMA.solution : OMA.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro p hp _ _ hcard
  have hmin : 2 ^ 28 ≤ 2 * p + 1 := by
    calc
      2 ^ 28 ≤ 2 ^ (2 * p + 1).primeFactors.card := Nat.pow_le_pow_right (by decide) hcard
      _ = ∏ _q ∈ (2 * p + 1).primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ q ∈ (2 * p + 1).primeFactors, q :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
          (fun _ hq => (Nat.prime_of_mem_primeFactors hq).two_le)
      _ ≤ 2 * p + 1 := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _)
  omega
