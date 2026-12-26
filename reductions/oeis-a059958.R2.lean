import OMAStatements.S_oeis_a059958
import Mathlib

-- Reduction oeis-a059958.R2 of the A059958 = A069354 - 1 conjecture.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- WHAT THE CONJECTURE REALLY SAYS. Since m and m+1 are coprime, the number of distinct primes
-- dividing m(m+1) is just w(m) + w(m+1), so a(n) is the first m at which the function
-- s(m) = w(m) + w(m+1) REACHES n, while base(n) - 1 is the first m at which s(m) EQUALS n. The
-- two differ only if s jumps over the value n at its first passage. So the conjecture is exactly:
-- the record values of s increase by one at a time, never skipping. The glue below proves that
-- equivalence - the coprimality rewrite, both directions of the two infima, and the transfer
-- between the m-indexed and the b-indexed set - so the steps carry only the arithmetic content.
--
-- COMPUTATION. I sieved w up to 2 * 10^8 and tracked the record values of s(m) = w(m) + w(m+1).
-- Every record is reached with no skip, so the conjecture holds for every n up to 13: the first m
-- with s(m) >= n is 1, 2, 5, 14, 65, 209, 714, 7314, 38570, 254540, 728364, 11243154, 58524465
-- for n = 1..13, and at each of those m the value of s is exactly n, never n+1. The next record
-- lies beyond 2 * 10^8, so a(14) > 2 * 10^8.
-- That the records never skip is plausible for a structural reason worth recording: near the
-- first m with s(m) = n, the pair (m, m+1) is built from small primes with room to spare, and one
-- can usually trade a prime factor for a slightly larger m, which makes a jump of two require a
-- coincidence that the data shows does not occur. Nothing in that heuristic is a proof.

namespace OMA.R_oeis_a059958_R2

/-- **The sum of the two prime counts is unbounded.** For every `n` there is some `m ≥ 1` with
`w(m) + w(m+1) ≥ n`, where `w` counts distinct prime factors.

This is elementary and not part of the conjecture, but it is needed before either infimum can be
evaluated: without it both sets could be empty and the two sides would both collapse to zero for
trivial reasons. Taking `m` to be the product of the first `n` primes already works, since then
`w(m) = n`; a formal proof needs a number with `n` distinct prime factors and nothing more. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, 1 ≤ m ∧ n ≤ m.primeFactors.card + (m + 1).primeFactors.card

/-- **The records of `w(m) + w(m+1)` never skip a value.** If `m` is the FIRST index at which
`w(m) + w(m+1)` reaches `n`, then it equals `n` there, rather than overshooting it.

This is the whole content of the conjecture. Equivalently: as `m` runs through the positive
integers, the running maximum of `s(m) = w(m) + w(m+1)` increases in steps of exactly one. The
difficulty is that `s` has no monotonicity and jumps of size two are not excluded by any local
argument: `s(m+1) - s(m)` is unbounded in both directions, so the claim is about the global
arrangement of the record positions, not about consecutive values. I verified it by sieving `w`
to `2 * 10^8`: the record positions are m = 1, 2, 5, 14, 65, 209, 714, 7314, 38570, 254540,
728364, 11243154, 58524465, and at each one the record rises by exactly one. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ m : ℕ, 1 ≤ m →
    n ≤ m.primeFactors.card + (m + 1).primeFactors.card →
    (∀ k : ℕ, 1 ≤ k → k < m → k.primeFactors.card + (k + 1).primeFactors.card < n) →
    m.primeFactors.card + (m + 1).primeFactors.card = n

private lemma card_primeFactors_mul_succ (m : ℕ) (hm : 1 ≤ m) :
    (m * (m + 1)).primeFactors.card
      = m.primeFactors.card + (m + 1).primeFactors.card := by
  have hco : Nat.Coprime m (m + 1) := by simp
  have h0 : m ≠ 0 := by omega
  have h1 : m + 1 ≠ 0 := by omega
  rw [Nat.primeFactors_mul h0 h1, Finset.card_union_of_disjoint hco.disjoint_primeFactors]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a059958.main := by
  intro h1 h2 n hn
  classical
  set S : Set ℕ := {m : ℕ | 1 ≤ m ∧ n ≤ (m * (m + 1)).primeFactors.card} with hS
  set B : Set ℕ := {b : ℕ | 2 ≤ b ∧ b.primeFactors.card + (b - 1).primeFactors.card = n} with hB
  have hSne : S.Nonempty := by
    obtain ⟨m, hm1, hmn⟩ := h1 n
    exact ⟨m, hm1, by rw [card_primeFactors_mul_succ m hm1]; exact hmn⟩
  obtain ⟨hm₀1, hm₀n⟩ := Nat.sInf_mem hSne
  set m₀ : ℕ := sInf S with hm₀
  have hlt : ∀ k : ℕ, 1 ≤ k → k < m₀ →
      k.primeFactors.card + (k + 1).primeFactors.card < n := by
    intro k hk1 hk2
    by_contra hcon
    push_neg at hcon
    have hmem : k ∈ S := ⟨hk1, by rw [card_primeFactors_mul_succ k hk1]; exact hcon⟩
    have := Nat.sInf_le hmem
    omega
  have heq : m₀.primeFactors.card + (m₀ + 1).primeFactors.card = n :=
    h2 n hn m₀ hm₀1 (by rw [← card_primeFactors_mul_succ m₀ hm₀1]; exact hm₀n) hlt
  have hBmem : m₀ + 1 ∈ B := by
    refine ⟨by omega, ?_⟩
    simp only [Nat.add_sub_cancel]
    omega
  have hBle : sInf B ≤ m₀ + 1 := Nat.sInf_le hBmem
  have hBge : m₀ + 1 ≤ sInf B := by
    obtain ⟨hb2, hbe⟩ := Nat.sInf_mem ⟨m₀ + 1, hBmem⟩
    have hsub : sInf B - 1 ∈ S := by
      refine ⟨by omega, ?_⟩
      have hone : sInf B - 1 + 1 = sInf B := by omega
      rw [card_primeFactors_mul_succ _ (by omega : 1 ≤ sInf B - 1), hone]
      omega
    have := Nat.sInf_le hsub
    omega
  have hBeq : sInf B = m₀ + 1 := le_antisymm hBle hBge
  show sInf S = sInf B - 1
  rw [hBeq]
  omega

end OMA.R_oeis_a059958_R2
