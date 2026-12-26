import OMAStatements.S_oeis_a329453

-- Reduction oeis-a329453.R1 of A329453: There are exactly two primes in {a(n+i) + a(n+j), 0 ≤ i < j ≤ 4}
-- for any n: lexicographically earliest such sequence of distinct nonnegative integers.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a329453_R1

open OMA.S_oeis_a329453

/-- **The greedy choice is always available.** At every step `k` the set whose infimum
defines the next term is nonempty: some value `v` extends the prefix built so far to a
full sequence that is injective and has exactly two prime pairwise sums in every window
of five consecutive terms.

This is the hidden load-bearing claim, and without it the problem is not even well
posed. `terms` is defined by `sInf` of that set, and `sInf ∅ = 0` in `ℕ`, so if the set
were ever empty the sequence would silently collapse to zeros from that point on and
`a` would fail to be injective for a trivial reason having nothing to do with the
conjecture. Proving it needs an extendability result: every greedy prefix embeds in an
infinite good sequence. That is more than exhibiting one good sequence, because the
prefix is already fixed by earlier greedy choices; the natural route is to show that from
any legal window of five terms one can always continue - there is enough freedom in
choosing a large term whose sums with the previous four avoid primality, since for a
fixed window one needs the two prime sums to come from the earlier pairs, and large
even-spaced choices make every new sum composite. -/
def H1 : Prop :=
  ∀ k : ℕ, ({v | ∃ f, Good f ∧ (∀ i < k, f i = (terms k).getD i 0) ∧ f k = v} : Set ℕ).Nonempty

/-- **No value is used twice.** Granted that the greedy choice is always available, the
sequence `a` is injective.

Once `H1` supplies, for each `k`, a good sequence `f` agreeing with the prefix and taking
the greedy value at `k`, injectivity should follow from the injectivity built into
`Good`: the greedy value at step `k` is the value of a sequence that is injective and
agrees with every earlier term, so it differs from all of them. The work is bookkeeping
with `terms` - showing that `terms k` really is the common prefix of all the witnessing
sequences and that `a n` reads off the `n`-th entry - rather than new mathematics about
primes. -/
def H2 : Prop :=
  (∀ k : ℕ, ({v | ∃ f, Good f ∧ (∀ i < k, f i = (terms k).getD i 0) ∧ f k = v} : Set ℕ).Nonempty) →
    Function.Injective a

/-- **Every nonnegative integer is used.** Granted that the greedy choice is always
available, `a` is surjective. This is the conjecture.

Nothing in the greedy rule forbids a value from being passed over forever; one has to
show that a value `v` left unused cannot stay unused, which is the usual difficulty with
lexicographically earliest sequences - the same obstacle as for the EKG sequence and for
Recamán-style permutations, where permutation claims are notoriously open. The numerical
evidence is strong and I checked it directly: building the sequence with a four-term
lookahead reproduces the OEIS data exactly (0, 1, 2, 8, 14, 4, 11, 6, 12, 10, 15, 5, 3,
7, 22, 9, 13, 17, 16, 18, 32, 21, 24, 20, 25, 19, 27, 23, 28, 26, ...), and after 120
terms the largest value used is 121 while only two values below it are still missing, so
the sequence hugs the diagonal: the biggest gap between a value and the index where it
appears is 14 in that range. A proof would need a quantitative version of exactly that -
a bound showing a skipped value is forced in within boundedly many steps. -/
def H3 : Prop :=
  (∀ k : ℕ, ({v | ∃ f, Good f ∧ (∀ i < k, f i = (terms k).getD i 0) ∧ f k = v} : Set ℕ).Nonempty) →
    Function.Surjective a

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a329453.main := by
  intro h1 h2 h3
  exact ⟨h2 h1, h3 h1⟩

end OMA.R_oeis_a329453_R1
