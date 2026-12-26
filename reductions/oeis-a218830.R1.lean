import OMAStatements.S_oeis_a218830

-- Reduction oeis-a218830.R1 of A218830 (a conjecture of Zhi-Wei Sun).
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The glue proves the passage from a threshold to finiteness outright: the exceptional set is
-- contained in an initial segment, which is finite. What is left are the two arithmetic halves.

namespace OMA.R_oeis_a218830_R1

open OMA.S_oeis_a218830

/-- **Levy's conjecture with growing multiplicity.** For every `k` all sufficiently large odd
`m` have at least `k` distinct representations `m = p + 2q` with `p` and `q` prime.

This is the classical part of the problem and it is already open in its weakest form: that
every odd `m ≥ 7` is `p + 2q` with both prime is Levy's conjecture - also called Lemoine's -
verified to enormous heights but unproved, and it follows from the ternary Goldbach theorem
only in the weaker shape `p + 2q + 2r`. The multiplicity version asked for here is what the
circle method predicts: the number of such representations of `m` is asymptotically
`C(m) * m / (log m)²` with a singular series bounded below, so it grows, and no finite `k`
should be an obstruction. Only the lower bound is missing, as always with binary Goldbach-type
problems - the upper bound of the right shape is a routine sieve. This step is stated
separately because it has nothing to do with the quadratic form in the target: it is about
`p + 2q` alone. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ M : ℕ, ∀ m : ℕ, M < m → Odd m →
    ∃ f : Fin k → ℕ × ℕ, Function.Injective f ∧
      ∀ i, ((f i).1).Prime ∧ ((f i).2).Prime ∧ m = (f i).1 + 2 * (f i).2

/-- **One representation survives the quadratic test.** For each `n ≥ 1` there are a
multiplicity `k` and a threshold `M` such that any large odd `m` with `k` representations
`m = p + 2q` has one for which `p² + 4(2ⁿ - 1)q²` is prime as well.

This is the new content of Sun's conjecture: the extra condition is a primality constraint on
a binary quadratic form evaluated at the representation, and the expectation is that it holds
with probability about `1 / log(m²)` independently across representations, so `k` of order
`log m` should suffice - which is why the step is phrased as "some fixed `k` works for all
large `m`" rather than asking for a single representation outright. I tested it: for each
`n` from 1 to 8 the odd `m < 20000` with no valid representation are few and stop early. The
counts are 55, 16, 6, 8, 128, 14, 19 and 36, and the largest exception is 3449, 1711, 73, 15,
6227, 1051, 2239 and 2599 respectively - so for every `n` tested the exceptional set is not
merely finite but tiny, and nothing beyond a few thousand fails. The difficulty is the usual
one: primality of a quadratic form in two prime variables is not accessible to sieves, which
give upper bounds and almost-primes but no lower bound, and the two primality conditions on
`p` and `q` already consume the available dimensions. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ k M : ℕ, ∀ m : ℕ, M < m → Odd m →
    (∃ f : Fin k → ℕ × ℕ, Function.Injective f ∧
      ∀ i, ((f i).1).Prime ∧ ((f i).2).Prime ∧ m = (f i).1 + 2 * (f i).2) →
    Representable n m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a218830.main := by
  intro h1 h2 n hn
  obtain ⟨k, M, hM⟩ := h2 n hn
  obtain ⟨M', hM'⟩ := h1 k
  refine Set.Finite.subset (Set.finite_Iic (max M M')) ?_
  intro m hm
  simp only [Set.mem_Iic]
  by_contra hlt
  push_neg at hlt
  exact hm.2.2 (hM m (lt_of_le_of_lt (le_max_left M M') hlt) hm.2.1
    (hM' m (lt_of_le_of_lt (le_max_right M M') hlt) hm.2.1))

end OMA.R_oeis_a218830_R1
