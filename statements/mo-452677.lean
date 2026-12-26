import Mathlib

/-!
Source: https://mathoverflow.net/questions/452677
Credit: @Kay0k1

Exact arithmetic core linking Gross-Zagier I (On Singular Moduli) and the N = 1
local height computation of Gross-Zagier II (Heegner Points and Derivatives of L-series).

Proved scope:
- (1) Local valuation closed form at a prime power p^a for the Gross-Zagier
  factorization exponent v(a, eps) = sum_{k=0}^{a} eps^(a-k) * k:
  * Split case (eps = 1): 2 * v(a, 1) = a * (a + 1).
  * Inert case (eps = -1): 2 * v(2*m, -1) = 2*m and 2 * v(2*m + 1, -1) = 2*m + 2.
- (2) Inert-prime parity vanishing: for the character divisor sum
  sigma_eps(a) = sum_{k=0}^{a} (-1)^k, we have sigma_eps(2*m + 1) = 0 and
  sigma_eps(2*m) = 1 (explaining why only inert primes with odd exponent divide
  the norm J(d_1, d_2) in On Singular Moduli).
- (3) Fundamental discriminant divisibility congruence: for any integers
  d_1, d_2 congruent to 0 or 1 mod 4 and any integer x congruent to d_1 * d_2 mod 2,
  we have 4 | (d_1 * d_2 - x^2), ensuring that n = (d_1 * d_2 - x^2) / 4 is an integer
  in the Gross-Zagier sum over |x| < sqrt(d_1 * d_2).

Caveat: Full CM curve arithmetic, Shimura/Deuring lifting, and the Neron-Tate
local height pairing on J_0(N) are outside Mathlib; this statement formalizes
the exact local exponent, parity-vanishing, and discriminant-index arithmetic
shared by both Gross-Zagier papers at N = 1.
-/

namespace OMA.S_mo_452677

theorem main :
  -- (1a) Split prime local exponent: 2 * sum_{k=0}^{a} k = a * (a + 1)
  (∀ a : ℕ,
    2 * (∑ k ∈ Finset.range (a + 1), (k : ℤ)) = (a : ℤ) * ((a : ℤ) + 1)) ∧
  -- (1b) Inert prime local exponent: closed forms for even and odd powers
  (∀ m : ℕ,
    (∑ k ∈ Finset.range (2 * m + 1), (-1 : ℤ) ^ (2 * m - k) * (k : ℤ)) = (m : ℤ) ∧
    (∑ k ∈ Finset.range (2 * m + 2), (-1 : ℤ) ^ (2 * m + 1 - k) * (k : ℤ)) = (m : ℤ) + 1) ∧
  -- (2) Inert character divisor sum vanishes at odd powers and equals 1 at even powers
  (∀ m : ℕ,
    (∑ k ∈ Finset.range (2 * m + 2), (-1 : ℤ) ^ k) = 0 ∧
    (∑ k ∈ Finset.range (2 * m + 1), (-1 : ℤ) ^ k) = 1) ∧
  -- (3) Gross-Zagier discriminant congruence: 4 | (d1 * d2 - x^2)
  (∀ d₁ d₂ x : ℤ,
    (d₁ % 4 = 0 ∨ d₁ % 4 = 1) →
    (d₂ % 4 = 0 ∨ d₂ % 4 = 1) →
    x % 2 = (d₁ * d₂) % 2 →
    (4 : ℤ) ∣ (d₁ * d₂ - x ^ 2)) := by
  sorry

end OMA.S_mo_452677
