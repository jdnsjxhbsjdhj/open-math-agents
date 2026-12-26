import OMAReductions.R_oeis_a135528_R1
import Mathlib

-- Step: hypothesis H2 of the reduction, the parity half. Mod 2 the absolute difference is a
-- sum: dist a b % 2 = (a + b) % 2. Row 0 is 1, 2, then odd primes, so mod 2 it reads
-- 1, 0, 1, 1, 1, ... and every later row k reads k % 2, 1, 0, 0, ... One induction on k covers
-- both shapes: T k 0 % 2 = max k 1 % 2 and T k (j + 1) % 2 = (min j 1 + min k 1) % 2; each
-- case is closed by grind from the equations of T and Nat.dist and, for row 0, the facts that
-- the 0th prime is 2 and every later prime is at least 3, hence odd.

theorem OMA.solution : OMA.R_oeis_a135528_R1.H2 := by
  open S_oeis_a135528 Nat in
  intro k
  have : T k 0 % 2 = max k 1 % 2 ∧ ∀ j, T k (j + 1) % 2 = (j ⊓ 1 + k ⊓ 1) % 2 := by
    induction k <;> grind [T, Nat.dist, nth_prime_zero_eq_two, add_two_le_nth_prime, (prime_nth_prime _).eq_two_or_odd]
  lia
