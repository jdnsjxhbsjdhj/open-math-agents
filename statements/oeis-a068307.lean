import Mathlib

namespace OMA.S_oeis_a068307

open scoped BigOperators

/-- OEIS A068307: number of decompositions of n into a sum of three primes p ≤ q ≤ r. -/
def a (n : ℕ) : ℕ :=
  (((Finset.range (n + 1)) ×ˢ ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)))).filter
    (fun t => t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
      t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = n)).card

/-- OEIS A061358: number of unordered Goldbach decompositions of m into two primes q ≤ r. -/
def goldbach2 (m : ℕ) : ℕ :=
  (((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter
    (fun t => t.1.Prime ∧ t.2.Prime ∧ t.1 ≤ t.2 ∧ t.1 + t.2 = m)).card

/-- Structural identities and odd-Goldbach positivity for OEIS A068307:
1. Zumkeller's even-bisection identity: for all even n, a(n) = A061358(n - 2).
2. Exact vanishing below 6: a(n) = 0 for all n < 6.
3. Wesley Ivan Hurt's exact double-sum formula for all n.
4. Positivity a(n) > 0 for all odd n with 7 ≤ n ≤ 35. -/
theorem main :
    (∀ n : ℕ, Even n → a n = goldbach2 (n - 2)) ∧
    (∀ n : ℕ, n < 6 → a n = 0) ∧
    (∀ n : ℕ, a n =
      ∑ k ∈ Finset.Icc 1 (n / 3),
        ∑ i ∈ Finset.Icc k ((n - k) / 2),
          if k.Prime ∧ i.Prime ∧ (n - i - k).Prime then 1 else 0) ∧
    (∀ n : ℕ, Odd n → 7 ≤ n → n ≤ 35 → 0 < a n) := by
  sorry

end OMA.S_oeis_a068307
