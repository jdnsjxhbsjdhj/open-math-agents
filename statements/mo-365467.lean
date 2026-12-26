import Mathlib

/-!
# Sieve of Eratosthenes Criterion: Trial Division Up to `√n`

Source: https://mathoverflow.net/questions/365467 (question body on fast
interval primality testing and the sieve of Eratosthenes up to `10²⁰`).

For every integer `n ≥ 2`, `n` is prime **if and only if** no prime `p` with
`p * p ≤ n` divides `n`.
Moreover, for any upper bound `N : ℕ` with `n ≤ N` and integer square root
`B` satisfying `N < (B + 1) * (B + 1)`, every prime `p` with `p * p ≤ n`
satisfies `p ≤ B` (so sieving `[1, N]` only requires primes `p ≤ B`).

What is not formalized: cache-friendly CPU or GPU implementations of segmented
wheel sieves up to `10²⁰`.

Credit: @yhay81
-/

namespace OMA.S_mo_365467

theorem main : (∀ n : ℕ, 2 ≤ n → (n.Prime ↔ ∀ p : ℕ, p.Prime → p * p ≤ n → ¬ p ∣ n)) ∧ (∀ n N B : ℕ, n ≤ N → N < (B + 1) * (B + 1) → ∀ p : ℕ, p * p ≤ n → p ≤ B) := by sorry

end OMA.S_mo_365467
