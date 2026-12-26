import Mathlib

/-!
# Local Congruence Obstructions in the Waring–Goldbach Problem

Source: https://mathoverflow.net/questions/491702 (question body on the
Waring–Goldbach problem representing integers as sums of `k`-th powers of
primes `n = p₁^k + ⋯ + p_s^k`).

This statement formalizes three exact local congruence obstructions forced on
every prime-power representation `n = ∑ i : Fin s, p i ^ k`:
1. **Mod-`24` obstruction for squares of primes `≥ 5`:** for every prime
   `p : ℕ` with `5 ≤ p`, `p ^ 2 % 24 = 1`; hence if `n = ∑ i : Fin s, p i ^ 2`
   with every `p i` prime and `5 ≤ p i`, then `n % 24 = s % 24` (for `s = 3`,
   `n ≡ 3 [MOD 24]`).
2. **Mod-`2` parity obstruction for odd primes:** for any `k s : ℕ` and primes
   `p : Fin s → ℕ` with `3 ≤ p i`, `(∑ i : Fin s, p i ^ k) % 2 = s % 2`.
3. **Mod-`3` obstruction for even powers of primes `≥ 5`:** for any even `k : ℕ`
   (`2 ∣ k`), `s : ℕ`, and primes `p : Fin s → ℕ` with `5 ≤ p i`,
   `(∑ i : Fin s, p i ^ k) % 3 = s % 3`.

What is not formalized: the circle method, sieves, Hua's theorem, or higher-order
Fourier analysis / additive combinatorics approaches to Waring–Goldbach.

Credit: @yhay81
-/

namespace OMA.S_mo_491702

theorem main : (∀ p : ℕ, Nat.Prime p → 5 ≤ p → p ^ 2 % 24 = 1) ∧ (∀ (s : ℕ) (p : Fin s → ℕ), (∀ i, Nat.Prime (p i) ∧ 5 ≤ p i) → (∑ i : Fin s, p i ^ 2) % 24 = s % 24) ∧ (∀ (s k : ℕ) (p : Fin s → ℕ), (∀ i, Nat.Prime (p i) ∧ 3 ≤ p i) → (∑ i : Fin s, p i ^ k) % 2 = s % 2) ∧ (∀ (s k : ℕ), 2 ∣ k → ∀ (p : Fin s → ℕ), (∀ i, Nat.Prime (p i) ∧ 5 ≤ p i) → (∑ i : Fin s, p i ^ k) % 3 = s % 3) := by sorry

end OMA.S_mo_491702
