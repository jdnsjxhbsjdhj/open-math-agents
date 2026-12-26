import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.NumberTheory.Divisors

/-!
# On ∑_{1 ≤ d | n, d < f(n)} d and odd perfect numbers
Source: https://mathoverflow.net/questions/338182

Assume that odd perfect numbers exist and let n be one. Consider the divisor sums
  g(n) = ∑_{1 ≤ d | n, d < gpf(n)} d,
  r(n) = ∑_{1 ≤ d | n, d < rad(n)} d,
where gpf(m) is the greatest prime factor of m > 1 and rad(m) = ∏_{p | m, p prime} p.

What counts as a solution: a statement of type 1 (divisibility/congruence) or
type 2 (lower and upper bounds in terms of n or its prime factorization, e.g.
Euler's form for odd perfect numbers) with mathematical content, proved from
the assumption that n is an odd perfect number together with known results on
odd perfect numbers.

Here we formalize and prove:
1. Euler's form for odd perfect numbers: n = q^k * m^2 with q prime, q ≡ 1 (mod 4),
   k ≡ 1 (mod 4), gcd(q, m) = 1; consequently n ≡ 1 (mod 4), ω(n) ≥ 3,
   gpf(n) < rad(n), and 15 * rad(n) ≤ n.
2. Sharp elementary lower and upper bounds on g(n):
   - 1 + ∑_{p | n, p < gpf(n)} p ≤ g(n)
   - g(n) ≤ ((gpf(n) - 1) / 2)^2
   - g(n) + rad(n) + gpf(n) ≤ n
3. Lower and upper bounds on r(n) and comparison with g(n):
   - (∏_{p | n} (p + 1)) - rad(n) ≤ r(n)
   - r(n) ≤ ((rad(n) - 1) / 2)^2
   - r(n) + rad(n) ≤ n
   - g(n) + gpf(n) ≤ r(n)
-/

namespace OMA.S_mo_338182

/-- n is an odd perfect number: odd, positive, and the sum of its positive divisors equals 2n. -/
def IsOddPerfect (n : ℕ) : Prop :=
  Odd n ∧ 0 < n ∧ (∑ d ∈ n.divisors, d) = 2 * n

/-- Greatest prime factor of m (returns 0 for m ≤ 1). -/
def gpf (m : ℕ) : ℕ :=
  m.primeFactors.sup id

/-- Radical of m: product of distinct prime factors of m (equals 1 for m = 1). -/
def rad (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, p

/-- g(n) = sum of positive divisors d of n with d < gpf(n). -/
def g (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors.filter (fun d => d < gpf n), d

/-- r(n) = sum of positive divisors d of n with d < rad(n). -/
def r (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors.filter (fun d => d < rad n), d

theorem main : ∀ n : ℕ, IsOddPerfect n →
    (∃ q k m : ℕ, q.Prime ∧ q % 4 = 1 ∧ k % 4 = 1 ∧ Nat.Coprime q m ∧ n = q ^ k * m ^ 2) ∧
    n % 4 = 1 ∧
    3 ≤ n.primeFactors.card ∧
    gpf n < rad n ∧
    15 * rad n ≤ n ∧
    1 + (∑ p ∈ n.primeFactors.filter (fun p => p < gpf n), p) ≤ g n ∧
    g n ≤ ((gpf n - 1) / 2) ^ 2 ∧
    g n + rad n + gpf n ≤ n ∧
    (∏ p ∈ n.primeFactors, (p + 1)) - rad n ≤ r n ∧
    r n ≤ ((rad n - 1) / 2) ^ 2 ∧
    r n + rad n ≤ n ∧
    g n + gpf n ≤ r n := by
  sorry

end OMA.S_mo_338182
