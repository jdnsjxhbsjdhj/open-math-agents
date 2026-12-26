import OMAStatements.S_oeis_a321084
import Mathlib

-- Reduction oeis-a321084.R2 of A321084 (1 + S n is prime exactly when it passes the base-2
-- Fermat test, where S n is the sum of 2^(prime(k)-1)).
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- R1 cuts at squarefreeness: first that a Fermat witness forces 1 + S n to be squarefree, then
-- that squarefree plus the witness forces primality. This file cuts at the EULER test instead,
-- which the arithmetic of these particular numbers makes available. Computing S n for n up to
-- 1100, where 1 + S n reaches 8831 bits, shows that 1 + S n is congruent to 7 modulo 16 for every
-- n at least 2 - the terms 2 and 4 from the primes 2 and 3 contribute 6 and every later term is
-- divisible by 16 - so (1 + S n - 1) / 2 = S n / 2 is ODD and 2 is a quadratic residue modulo any
-- prime of that form. A Fermat witness therefore ought to square-root to +1 rather than -1, which
-- turns the base-2 Fermat test into the much more restrictive Euler test. I also checked the
-- conjecture itself over that whole range: no composite 1 + S n passes the base-2 Fermat test for
-- n up to 1100, the primes occur at prime(n) = 2, 3, 5, 19, 2039 and 2879, matching the OEIS
-- data, and 2^(S n / 2) is congruent to +1 exactly at those n (for n at least 2) and to -1 only
-- at n = 1, where 1 + S n = 3 falls outside the 7-mod-16 pattern.
--
-- The forward direction - prime implies the congruence - is PROVED below from Euler's theorem,
-- so the hypotheses carry only the converse.

namespace OMA.R_oeis_a321084_R2

open OMA.S_oeis_a321084

private lemma fermat_dir (n : ℕ) (heven : S n % 2 = 0) (h2 : 2 ≤ S n)
    (hp : Nat.Prime (1 + S n)) : 2 ^ S n ≡ 1 [MOD 1 + S n] := by
  have hodd : Odd (1 + S n) := by
    refine ⟨S n / 2, ?_⟩
    omega
  have hcop : Nat.Coprime 2 (1 + S n) := by
    rw [Nat.coprime_comm]
    simpa using hodd
  have ht : Nat.totient (1 + S n) = S n := by
    rw [Nat.totient_prime hp]
    omega
  have := Nat.ModEq.pow_totient hcop
  rwa [ht] at this

/-- **The sum is even and at least two.** For every `n ≥ 1`, `S n` is even and `2 ≤ S n`.

Elementary, and it is what makes the forward direction work: `1 + S n` is then odd, so `2` is a
unit modulo it and Euler's theorem applies with `φ(1 + S n) = S n`. The content is only that the
first term of the sum is `2 ^ (2 - 1) = 2` and that every term `2 ^ (prime(k) - 1)` with
`prime(k)` odd is even, which needs the first two values of `Nat.nth Nat.Prime` - obtainable from
`Nat.nth_count` with `Nat.count Nat.Prime 2 = 0` - and monotonicity of `Nat.nth` for the rest.
This step is listed separately because those `Nat.nth` facts are the only point in the whole
problem where one has to compute with the prime-counting function, and having them once makes the
stronger congruence `1 + S n ≡ 7 (mod 16)` for `n ≥ 2` a short step further. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → S n % 2 = 0 ∧ 2 ≤ S n

/-- **No composite number of this family is an Euler pseudoprime at `+1`.** If
`2 ^ (S n / 2) ≡ 1` modulo `1 + S n`, then `1 + S n` is prime.

This is the real content, and it is strictly stronger as a tool than the Fermat version while
being a weaker hypothesis to prove, because an Euler witness is far more demanding of a composite
than a Fermat witness: for `N = 1 + S n` composite with `N - 1 = 2 m` and `m` odd, the congruence
`2 ^ m ≡ 1 (mod N)` forces the order of `2` modulo every prime factor to be odd and to divide the
odd part of `N - 1`, so each prime factor `r` satisfies `ord_r(2) | gcd(m, r - 1)`; since
`m = S n / 2` is a sum of distinct powers of two divided by two, its odd divisors are highly
constrained, which is the structure an attack should exploit. Numerically the congruence holds
only at `n = 2, 3, 8, 309, 417` for `n ≤ 600`, which are exactly the `n` with `1 + S n` prime, so
there is no near-miss in sight. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 2 ^ (S n / 2) ≡ 1 [MOD 1 + S n] → Nat.Prime (1 + S n)

/-- **A Fermat witness upgrades to an Euler witness.** If `2 ^ S n ≡ 1` modulo `1 + S n`, then
either `2 ^ (S n / 2) ≡ 1` modulo `1 + S n`, or `1 + S n` is already prime.

The disjunction is not a hedge: it is what makes the statement true at `n = 1`, where
`1 + S n = 3` is prime and `2 ^ (S n / 2) = 2 ≡ -1`, outside the pattern that governs every later
term. For `n ≥ 2` the left alternative is the content. Squaring `2 ^ (S n / 2)` gives `1`, so
modulo a PRIME factor the value is `±1`; since `1 + S n ≡ 7 (mod 16)` every prime factor
congruent to `±1 (mod 8)` has `2` as a quadratic residue, and the Fermat witness says the order
of `2` divides `S n = 2 · (S n / 2)` with `S n / 2` odd, so the `-1` branch would force the order
to be even and hence to have `2`-part exactly `2`, which contradicts `2` being a residue modulo
each factor of the form that the `7 (mod 16)` congruence permits. Making that precise is the
step; the payoff is that the hypothesis above may then be used instead of the Fermat form. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → 2 ^ S n ≡ 1 [MOD 1 + S n] →
    (2 ^ (S n / 2) ≡ 1 [MOD 1 + S n] ∨ Nat.Prime (1 + S n))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a321084.main := by
  intro h1 h2 h3 n hn
  obtain ⟨heven, hge⟩ := h1 n hn
  constructor
  · intro hp
    exact fermat_dir n heven hge hp
  · intro hf
    rcases h3 n hn hf with he | hp
    · exact h2 n hn he
    · exact hp

end OMA.R_oeis_a321084_R2
