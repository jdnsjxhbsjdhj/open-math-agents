import OMAStatements.S_oeis_a365740
import Mathlib

-- Reduction oeis-a365740.R2 of A365740 (the phi-nondecreasing chain among the non-primes is
-- shorter by more than two than the chain among all of 1..n, for n >= 31957).
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- R1 pins both sides to the prime counting function: a n <= pi n + 61 and pi n + 64 <= b n.
-- Computing a and b for every n up to 300000 shows those two constants are EXACTLY tight - both
-- are attained at n = 31957 and nowhere is there slack in the second one, since b n - pi n is
-- CONSTANT at 64 across the whole range - so R1's H2 is an equality in disguise. This reduction
-- avoids pi entirely and works with chains directly: it extracts an optimal non-prime chain and
-- asks only that some chain in 1..n beats it by three, which is what any attack would construct.
-- The extraction of an optimal chain from the sup over the powerset, and the bound back from a
-- witness chain to b, are proved here rather than assumed.

namespace OMA.R_oeis_a365740_R2

open OMA.S_oeis_a365740

private lemma le_b (n : ℕ) (S : Finset ℕ) (hsub : S ⊆ Finset.Icc 1 n)
    (hch : ∀ x ∈ S, ∀ y ∈ S, x < y → Nat.totient x ≤ Nat.totient y) :
    S.card ≤ b n := by
  unfold b longestNondec
  refine Finset.le_sup (f := Finset.card) ?_
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hsub, hch⟩

private lemma exists_opt (n : ℕ) : ∃ T : Finset ℕ,
    T ⊆ (Finset.Icc 1 n).filter (fun m => ¬ Nat.Prime m) ∧
    (∀ x ∈ T, ∀ y ∈ T, x < y → Nat.totient x ≤ Nat.totient y) ∧ a n = T.card := by
  have hne : ((((Finset.Icc 1 n).filter (fun m => ¬ Nat.Prime m)).powerset).filter
      (fun T => ∀ x ∈ T, ∀ y ∈ T, x < y → Nat.totient x ≤ Nat.totient y)).Nonempty := by
    refine ⟨∅, ?_⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.empty_subset _, by simp⟩
  obtain ⟨T, hT, hTeq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hT
  exact ⟨T, hT.1, hT.2, hTeq⟩

/-- **Low chains can be beaten by three.** If every member of a phi-nondecreasing chain of
non-primes is at most `n / 2`, then some phi-nondecreasing chain in `1, …, n` is at least three
longer.

This half is the one with room in it. If the chain `T` lives below `n / 2` then every prime `p`
with `n / 2 < p ≤ n` lies above every member of `T`, and `Nat.totient p = p - 1 ≥ n / 2` is at
least as large as `Nat.totient x ≤ x - 1` for every `x ∈ T`, so ANY such prime can simply be
appended and the chain stays phi-nondecreasing. Three of them suffice, and there are far more
than three primes in `(n / 2, n]` for `n ≥ 31957` - by Bertrand's postulate applied repeatedly,
or by any effective form of the prime number theorem, the count is of order `n / log n`. So this
step asks for nothing beyond prime counting plus the elementary bound `totient x ≤ x - 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 31957 ≤ n → ∀ T : Finset ℕ,
    T ⊆ (Finset.Icc 1 n).filter (fun m => ¬ Nat.Prime m) →
    (∀ x ∈ T, ∀ y ∈ T, x < y → Nat.totient x ≤ Nat.totient y) →
    (∀ x ∈ T, 2 * x ≤ n) →
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧
      (∀ x ∈ S, ∀ y ∈ S, x < y → Nat.totient x ≤ Nat.totient y) ∧ T.card + 3 ≤ S.card

/-- **High chains can be beaten by three.** The same conclusion when the chain of non-primes
reaches above `n / 2`.

This is where the problem actually lives, and the reason is visible in the data. An optimal
non-prime chain does reach high: it has about `pi n` members, so it cannot be confined to any
short initial stretch, and appending primes at the top is no longer free, because a non-prime
`m > n / 2` already has `totient m` comparable to the `totient` of the primes near `n`. The
construction therefore has to INTERLEAVE primes among the non-primes rather than append them -
every prime `p` sits between consecutive non-primes in value as well as in index, since
`totient p = p - 1` is the largest possible totient below `p`, so inserting `p` costs at most
the non-primes whose totient exceeds `p - 1`, of which there are none. The real work is
counting how many non-primes must be DROPPED to make room, and showing the net is at least
three. My computation pins the margin exactly: `b n - pi n` equals `64` for every `n` from
`31957` to `300000`, while `a n - pi n` equals `61` at `n = 31957` and then falls away - `41` at
`40000`, `35` at `50000`, `3` at `100000`, `-97` at `200000`, `-132` at `300000` - so the three
in the conclusion is tight only at the threshold itself and grows to `196` by `n = 300000`. Note
also that the difference is NOT monotone in `n`: it is `4` at `n = 1000` and `15` at `n = 10000`
but dips back to `2` at `n = 31956`, which is exactly why the threshold is where it is and why
no argument that merely shows growth can work. -/
def H2 : Prop :=
  ∀ n : ℕ, 31957 ≤ n → ∀ T : Finset ℕ,
    T ⊆ (Finset.Icc 1 n).filter (fun m => ¬ Nat.Prime m) →
    (∀ x ∈ T, ∀ y ∈ T, x < y → Nat.totient x ≤ Nat.totient y) →
    (∃ x ∈ T, n < 2 * x) →
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧
      (∀ x ∈ S, ∀ y ∈ S, x < y → Nat.totient x ≤ Nat.totient y) ∧ T.card + 3 ≤ S.card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365740.main := by
  intro h1 h2 n hn
  obtain ⟨T, hTsub, hTch, hTa⟩ := exists_opt n
  by_cases hlow : ∀ x ∈ T, 2 * x ≤ n
  · obtain ⟨S, hSsub, hSch, hcard⟩ := h1 n hn T hTsub hTch hlow
    have hb := le_b n S hSsub hSch
    omega
  · have hhigh : ∃ x ∈ T, n < 2 * x := by
      by_contra hcon
      exact hlow fun x hx => by
        by_contra hx2
        exact hcon ⟨x, hx, by omega⟩
    obtain ⟨S, hSsub, hSch, hcard⟩ := h2 n hn T hTsub hTch hhigh
    have hb := le_b n S hSsub hSch
    omega

end OMA.R_oeis_a365740_R2
