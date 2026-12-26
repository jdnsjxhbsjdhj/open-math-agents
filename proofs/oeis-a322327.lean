import OMAStatements.S_oeis_a322327

-- Problem: OEIS A322327, Schulte's conjecture that A005361(n) * k^omega(n) is multiplicative
-- Statement: statements/oeis-a322327.lean (declaration OMA.S_oeis_a322327.main)
-- Based on the proof by @schulzee: for coprime m and n the primes of m n split into those of m
-- and of n, each keeping its exponent, and omega is additive. A prime power p^e has one prime p
-- with exponent e.

open Finset ArithmeticFunction OMA.S_oeis_a322327

theorem OMA.solution : type_of% @OMA.S_oeis_a322327.main := fun k => by
  refine ⟨by simp [a], fun m n hm hn h => ?_, fun p e hp he => ?_⟩
  · simp +contextual only [a, Nat.primeFactors_mul hm.ne' hn.ne', prod_union h.disjoint_primeFactors, cardDistinctFactors_mul h, pow_add, Nat.factorization_eq_of_coprime_left h, Nat.factorization_eq_of_coprime_right h, ← Nat.mem_primeFactors_iff_mem_primeFactorsList]
    ring
  · simp [a, Nat.primeFactors_prime_pow he.ne' hp, cardDistinctFactors_apply_prime_pow hp he.ne', hp.factorization_pow]
    ring
