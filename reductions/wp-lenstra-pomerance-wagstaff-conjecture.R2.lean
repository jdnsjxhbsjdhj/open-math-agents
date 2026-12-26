import OMAStatements.S_wp_lenstra_pomerance_wagstaff_conjecture

-- Reduction wp-lenstra-pomerance-wagstaff-conjecture.R2 of the Lenstra-Pomerance-Wagstaff conjecture.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_wp_lenstra_pomerance_wagstaff_conjecture_R2

open Asymptotics Filter Topology OMA.S_wp_lenstra_pomerance_wagstaff_conjecture

/-- **From the exponent count to the target.** If the number of exponents `p ≤ N` with
`2^p - 1` prime is asymptotically `e^γ log₂ N`, the conjecture follows.

This is the change of variable, and it is bookkeeping rather than arithmetic: a Mersenne prime
below `x` is `2^p - 1` for an exponent `p` with `2^p - 1 < x`, i.e. `p` at most about
`log₂ x`, and the exponent is determined by the prime, so the two counting functions agree up
to the substitution `N = log₂ x`, which turns `log₂ N` into `log₂ log₂ x`. The care needed is
in the edge cases - `mersenne 1 = 1` is not prime, a composite exponent never gives a prime,
and the step function has to be compared with a continuous one - plus the fact that `ncard` of
the set in the target and the `Finset.card` of the filtered range are the same number. -/
def H1 : Prop :=
  (Tendsto
    (fun N : ℕ =>
      (((Finset.range (N + 1)).filter (fun p => (mersenne p).Prime)).card : ℝ) /
        Real.logb 2 (N : ℝ))
    atTop (𝓝 (Real.exp Real.eulerMascheroniConstant))) →
  ((fun x : ℝ => (mersennePrimeCount x : ℝ)) ~[atTop]
    (fun x : ℝ => Real.exp Real.eulerMascheroniConstant * Real.logb 2 (Real.logb 2 x)))

/-- **Upper bound on the exponent count.** For every `ε > 0`, eventually at most
`(e^γ + ε) log₂ N` exponents `p ≤ N` give a Mersenne prime.

Splitting the asymptotic into its two one-sided halves is the point of this reduction: the
existing reduction leaves the whole two-sided statement as one step, and the two directions
need genuinely different arguments. The upper bound is the direction where some structure is
available - a prime factor of `2^p - 1` is `≡ 1 (mod 2p)`, and the Lenstra-Pomerance-Wagstaff
heuristic that `2^p - 1` is prime with probability about `(e^γ log₂ p)/p` comes precisely from
summing that congruence restriction over possible factors, which is also what makes the
constant `e^γ` and not `1`. Summing the heuristic over primes `p ≤ N` gives `e^γ log₂ N`,
matching the 52 Mersenne primes known today against roughly `1.78 log₂ log₂ x`. What is
missing is any unconditional control at all: the trivial bound is the number of primes up to
`N`, exponentially larger than `log₂ N`, and no sieve applies, since `2^p - 1` is one number
per exponent rather than a value of a polynomial along a progression. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    (((Finset.range (N + 1)).filter (fun p => (mersenne p).Prime)).card : ℝ) ≤
      (Real.exp Real.eulerMascheroniConstant + ε) * Real.logb 2 (N : ℝ)

/-- **Lower bound on the exponent count.** For every `ε > 0`, eventually at least
`(e^γ - ε) log₂ N` exponents `p ≤ N` give a Mersenne prime.

This is the hopeless direction, and saying so precisely is useful: it contains the infinitude
of Mersenne primes, which is open, so no proof of this half can be easier than that. The
situation is in fact worse than it looks - it is not known either that infinitely many
`2^p - 1` with `p` prime are COMPOSITE, since the usual witness needs `p ≡ 3 (mod 4)` with
`2p + 1` prime, so that `2p + 1` divides `2^p - 1`, and the infinitude of Sophie Germain
primes in that class is itself conjectural. An attacker should treat the two halves
asymmetrically: the upper bound is where the heuristic's structure lives and where partial
results of the shape `O(log N)` would already be news, while this half is a repackaging of a
problem nobody can touch. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    (Real.exp Real.eulerMascheroniConstant - ε) * Real.logb 2 (N : ℝ) ≤
      (((Finset.range (N + 1)).filter (fun p => (mersenne p).Prime)).card : ℝ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_lenstra_pomerance_wagstaff_conjecture.main := by
  intro h1 h2 h3
  refine h1 (tendsto_order.2 ⟨?_, ?_⟩)
  · intro a ha
    have hε : 0 < Real.exp Real.eulerMascheroniConstant - a := by linarith
    filter_upwards [h3 ((Real.exp Real.eulerMascheroniConstant - a) / 2) (by linarith),
      eventually_gt_atTop 4] with N hN hN4
    have hpos : 0 < Real.logb 2 (N : ℝ) := by
      refine Real.logb_pos (by norm_num) ?_
      have : (4 : ℝ) < (N : ℝ) := by exact_mod_cast hN4
      linarith
    rw [lt_div_iff₀ hpos]
    nlinarith [hN, hpos]
  · intro b hb
    have hε : 0 < b - Real.exp Real.eulerMascheroniConstant := by linarith
    filter_upwards [h2 ((b - Real.exp Real.eulerMascheroniConstant) / 2) (by linarith),
      eventually_gt_atTop 4] with N hN hN4
    have hpos : 0 < Real.logb 2 (N : ℝ) := by
      refine Real.logb_pos (by norm_num) ?_
      have : (4 : ℝ) < (N : ℝ) := by exact_mod_cast hN4
      linarith
    rw [div_lt_iff₀ hpos]
    nlinarith [hN, hpos]

end OMA.R_wp_lenstra_pomerance_wagstaff_conjecture_R2
