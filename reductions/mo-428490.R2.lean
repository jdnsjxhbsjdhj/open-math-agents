import OMAStatements.S_mo_428490
import Mathlib

-- Reduction mo-428490.R2: a generalized Lucas-Lehmer criterion for Mersenne and Wagstaff
-- numbers, and the cubic analogues.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- R1 cuts the exponent range at p = 31 - a finite check below, the general case above. This file
-- cuts along the ARGUMENT instead, the way Lucas-Lehmer itself is proved: the test does not show
-- primality directly, it shows that every prime factor of N is larger than the square root of N,
-- and a number above 1 with no prime factor at or below its square root is prime. That last step
-- is PROVED here, so the hypotheses carry only the order-of-an-element content.
--
-- I checked the criterion numerically for every odd prime p below 320, in all four families, and
-- it is exact in BOTH directions there: the test holds precisely when N is prime. The exponents
-- it accepts are, for (2^p+1)/3: 3, 5, 7, 11, 13, 17, 19, 23, 31, 43, 61, 79, 101, 127, 167,
-- 191, 199, 313; for 2^p-1: 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127; for (3^p+1)/4: 3, 5, 7,
-- 13, 23, 43, 281; and for (3^p-1)/2: 3, 7, 13, 71, 103. Those are exactly the known Wagstaff,
-- Mersenne and cubic-analogue prime exponents in that range, with no false positive and no false
-- negative - which also confirms that the `idx` in the statement reproduces the exponent e of
-- the source question.

namespace OMA.R_mo_428490_R2

open OMA.S_mo_428490

private lemma prime_of_no_small_factor (n : ℕ) (h2 : 2 ≤ n)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → n < q * q) : n.Prime := by
  by_contra hnp
  have hq : (n.minFac).Prime := Nat.minFac_prime (by omega)
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hle : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have := h _ hq hdvd
  nlinarith [sq_nonneg (n.minFac)]

/-- **The quadratic families: every prime factor exceeds the square root.** For the Wagstaff
number `(2^p + 1)/3` and the Mersenne number `2^p - 1`, passing the test forces `N` to be at
least `2` and every prime factor `q` of `N` to satisfy `N < q * q`.

This is the Lucas-Lehmer mechanism stated as what it actually proves. In the classical case one
works in the ring `Z[√3]`, where `ω = 2 + √3` has norm `1`, and the recurrence
`S_i = S_(i-1)^2 - 2` is exactly `ω^(2^i) + ω^(-2^i)`; the congruence at step `p - 1` says that
`ω^(2^(p-1))` is congruent to a specific unit modulo `N`, which forces the order of `ω` modulo
any prime factor `q` to be exactly `2^p`. Since that order divides `q^2 - 1`, and in fact
divides `q + 1` or `q - 1` according to whether `3` is a quadratic residue mod `q`, one gets
`2^p ≤ q + 1`, hence `q` exceeds the square root of `N`. Nothing in that chain is specific to
Mersenne numbers: the same works for the Wagstaff number with the same starting value `7` and
the shifted target residue `2 T_e(3/2)`, which is what the source observed, and the two cases are
kept together here because they share the ring and differ only in the sign of `a` and in the
parity bookkeeping of `e`. The starting value `7 = 2 T_1(7/2)` and the targets `2`, `7`, `47`
are all units of the same ring, which is the reason the test can begin anywhere. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p →
    (test 2 7 3 (p : ℤ) p → 2 ≤ (N 2 p).natAbs ∧
      ∀ q : ℕ, q.Prime → q ∣ (N 2 p).natAbs → (N 2 p).natAbs < q * q) ∧
    (test (-2) 7 3 (p : ℤ) p → 2 ≤ (N (-2) p).natAbs ∧
      ∀ q : ℕ, q.Prime → q ∣ (N (-2) p).natAbs → (N (-2) p).natAbs < q * q)

/-- **The cubic families: every prime factor exceeds the square root.** The same for
`(3^p + 1)/4` and `(3^p - 1)/2`, where the iteration is `S_i = S_(i-1)^3 - 3 S_(i-1)` from
`S_0 = 52`.

The cubic case is genuinely different and deserves its own step. The iteration triples the
exponent rather than doubling it, so after `p - 1` steps one controls `ω^(3^(p-1))` and the order
argument has to run with `3` in place of `2`; the relevant unit is `ω = 2 + √3` again, but now
`52 = 2 T_1(52/2)` sits above the target `2 T_e(2)` and the index `e` is computed from `N`
itself rather than from `p`, which is the shape the source reports for `a = ±3` and which my
computation confirms. The numerical evidence is as clean here as in the quadratic case - the
test accepts exactly the exponents `3, 5, 7, 13, 23, 43, 281` for `(3^p + 1)/4` and
`3, 7, 13, 71, 103` for `(3^p - 1)/2`, with no discrepancy below `320` - but the order bound must
now beat `3^p` against `q + 1`, and `N` grows like `3^p` rather than `2^p`, so the two sides match
as before; the delicate point is that `3^(p-1)` is odd, so the usual "square to reach the order
exactly" step of Lucas-Lehmer has no analogue and the order has to be pinned by a different
divisibility argument. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p →
    (test 3 52 4 (N 3 p) p → 2 ≤ (N 3 p).natAbs ∧
      ∀ q : ℕ, q.Prime → q ∣ (N 3 p).natAbs → (N 3 p).natAbs < q * q) ∧
    (test (-3) 52 4 (N (-3) p) p → 2 ≤ (N (-3) p).natAbs ∧
      ∀ q : ℕ, q.Prime → q ∣ (N (-3) p).natAbs → (N (-3) p).natAbs < q * q)

theorem main : H1 → H2 → type_of% @OMA.S_mo_428490.main := by
  intro h1 h2 p hp h3
  obtain ⟨hw, hm⟩ := h1 p hp h3
  obtain ⟨hc, hd⟩ := h2 p hp h3
  refine ⟨fun ht => ?_, fun ht => ?_, fun ht => ?_, fun ht => ?_⟩
  · obtain ⟨h2le, hq⟩ := hw ht
    exact prime_of_no_small_factor _ h2le hq
  · obtain ⟨h2le, hq⟩ := hm ht
    exact prime_of_no_small_factor _ h2le hq
  · obtain ⟨h2le, hq⟩ := hc ht
    exact prime_of_no_small_factor _ h2le hq
  · obtain ⟨h2le, hq⟩ := hd ht
    exact prime_of_no_small_factor _ h2le hq

end OMA.R_mo_428490_R2
