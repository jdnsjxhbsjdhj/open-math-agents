import Mathlib

/-!
Source: https://mathoverflow.net/questions/359296
Credit: @Kay0k1

Milnor-Novikov binomial gcd criterion underlying the polynomial generators of
the unitary bordism ring pi_*(MU) (in particular the exceptional degrees
n = p^t - 1 for primes p, including odd primes): for every integer m >= 2,
the greatest common divisor of the interior binomial coefficients C(m, k)
(1 <= k <= m - 1) equals p when m = p^t is a prime power (p prime, t >= 1),
and equals 1 otherwise. This governs the divisibility of the Milnor
characteristic number s_n on unitary bordism classes.
-/

namespace OMA.S_mo_359296

theorem main :
  ∀ m : ℕ, 2 ≤ m →
    let g := (Finset.Ioo 0 m).gcd (fun k => Nat.choose m k)
    (∀ p t : ℕ, p.Prime → 1 ≤ t → m = p ^ t → g = p) ∧
    (¬ IsPrimePow m → g = 1) := by
  sorry

end OMA.S_mo_359296
