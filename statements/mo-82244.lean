import Mathlib

/- The arithmetic input behind the two ways of counting Mersenne primes.
First, if 2^n - 1 is prime then n is prime, which is why the naive count over all n and the
count over prime exponents concern the same set. Second, the divisor constraint used in the
heuristic of Wagstaff: for an odd prime p, every prime divisor q of 2^p - 1 satisfies
q = 1 modulo 2p and q = 1 or 7 modulo 8. Scope caveat: the probabilistic heuristics and the
comparison of the two asymptotic constants are not formalized. -/
namespace OMA.S_mo_82244

theorem main : (∀ n : ℕ, Nat.Prime (2 ^ n - 1) → Nat.Prime n) ∧
    (∀ p q : ℕ, Nat.Prime p → p ≠ 2 → Nat.Prime q → q ∣ 2 ^ p - 1 →
      q % (2 * p) = 1 ∧ (q % 8 = 1 ∨ q % 8 = 7)) := by
  sorry

end OMA.S_mo_82244
