import OMAStatements.S_mse_2960850

-- Reduction mse-2960850.R1 of "Could a Fermat prime divide an odd perfect number?".
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The split is Euler's: an odd perfect number is q^k * m^2 with q = k = 1 (mod 4), so every prime
-- other than the special q occurs to an EVEN exponent. H1 handles a Fermat prime in the square
-- part, H2 a Fermat prime as the special prime; the glue is the parity of the exponent.

namespace OMA.R_mse_2960850_R1

open OMA.S_mse_2960850

/-- **A Fermat prime cannot sit in the square part.** If `F = 2^(2^n) + 1` is prime and divides
an odd perfect `N` to an even power, there is a contradiction.

This is the case where the factor-chain machinery applies, and Fermat primes are the one family
for which it is sharpest: `F - 1` is a power of two, so in the multiplicative group mod `F`
every element has order a power of two, and Voight's survey singles this out as the reason
Fermat primes play a special role in the theory of odd perfect numbers - his Proposition 2.8
converts `F^ν ‖ σ(p^α)` into `ν` distinct primes of `N` congruent to `1 (mod F)`. Running the
chain in the other direction gives concrete obligations, which I computed: `σ(3²) = 13`,
`σ(3⁴) = 11²`, `σ(3⁶) = 1093`, `σ(5²) = 31`, `σ(5⁴) = 11 · 71`, `σ(5⁶) = 19531`,
`σ(17²) = 307`, `σ(17⁴) = 88741`, `σ(257²) = 61 · 1087`, `σ(65537²) = 37 · 116085511` and
`σ(65537⁶)` is itself a 29-digit prime. Each of these primes is forced to divide `N`, and the
`σ(3⁴) = 11²` case is the strongest, since a squared Fermat-type factor in `σ` forces two
distinct primes `≡ 1 (mod 11)`. Closing H1 means showing every even exponent leads to such a
chain that cannot terminate. -/
def H1 : Prop :=
  ∀ n N : ℕ, (2 ^ 2 ^ n + 1).Prime → Odd N → 0 < N →
    ArithmeticFunction.sigma 1 N = 2 * N →
    Even (N.factorization (2 ^ 2 ^ n + 1)) → ¬ (2 ^ 2 ^ n + 1) ∣ N

/-- **A Fermat prime cannot be the special prime.** If `F = 2^(2^n) + 1` is prime and divides an
odd perfect `N` to an odd power, there is a contradiction.

By Euler's theorem on odd perfect numbers exactly one prime - the special prime `q`, with
`q ≡ 1 (mod 4)` and an exponent `≡ 1 (mod 4)` - occurs to an odd power. So this step is about
`F` being that prime, and the case `n = 0` is immediate: `F = 3 ≡ 3 (mod 4)` can never be
special, so an odd exponent of `3` contradicts Euler's form at once. For `n ≥ 1` every Fermat
prime is `≡ 1 (mod 4)` and nothing elementary rules it out; the leverage is instead
quantitative. With `F` special and exponent `k`, the abundancy contributed by the special part
is `σ(F^k)/F^k < F/(F - 1) = 1 + 2^(-2^n)`, which for `n ≥ 2` is within `1/16` of one, so the
square part `m²` must carry an abundancy index extremely close to `2` on its own - and squares
are the worst possible shape for that, since `σ(m²)/m²` is bounded away from `2` unless `m` has
many distinct prime factors. Making that count explicit, against the known bound that an odd
perfect number has at least nine distinct prime factors (twelve if `3 ∤ N`), is the route. -/
def H2 : Prop :=
  ∀ n N : ℕ, (2 ^ 2 ^ n + 1).Prime → Odd N → 0 < N →
    ArithmeticFunction.sigma 1 N = 2 * N →
    Odd (N.factorization (2 ^ 2 ^ n + 1)) → ¬ (2 ^ 2 ^ n + 1) ∣ N

theorem main : H1 → H2 → type_of% @OMA.S_mse_2960850.main := by
  intro h1 h2 n N hF hodd hpos hperf hdvd
  rcases Nat.even_or_odd (N.factorization (2 ^ 2 ^ n + 1)) with he | ho
  · exact h1 n N hF hodd hpos hperf he hdvd
  · exact h2 n N hF hodd hpos hperf ho hdvd

end OMA.R_mse_2960850_R1
