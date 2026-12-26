import Mathlib

/-!
# Fibonacci bound for distinct subsequence sign words

Source: https://peterkagey.com/problems/060/ (Peter Kagey, Problem 60)

For a list of `n ≥ 2` distinct real numbers, assign to each subsequence of length at least two the
word of signs of the differences between its consecutive terms. Let `a(n)` be the largest number of
distinct words obtained over all such lists. Is `a(n) = F_{n+2} - 2`, where `F_0 = 0` and `F_1 = 1`?

Conventions:
* A subsequence keeps the order of the list and may skip terms (`List.Sublist`).
* A sign is `true` where the next term is larger and `false` where it is smaller; the terms are
  distinct, so no difference is zero.
* `Nat.fib` is the Fibonacci sequence with `Nat.fib 0 = 0` and `Nat.fib 1 = 1`.
* `main` states that, for every `n ≥ 2`, `F_{n+2} - 2` is the greatest number of distinct words of
  a list of `n` distinct real numbers. A proof of `main` answers the question with yes, a proof of
  its negation with no.

Credit: @JJYYY-JJY
-/

namespace OMA.S_kagey_060_sign_patterns_fibonacci

/-- The word of signs of the differences between consecutive terms of a list of real numbers:
`true` where the next term is larger, `false` where it is not. -/
noncomputable def signWord : List ℝ → List Bool
  | x :: y :: rest => decide (x < y) :: signWord (y :: rest)
  | _ => []

/-- The words of the subsequences of length at least two of the list `l`. -/
def words (l : List ℝ) : Set (List Bool) :=
  {w | ∃ s : List ℝ, s.Sublist l ∧ 2 ≤ s.length ∧ signWord s = w}

/-- For every `n ≥ 2`, the largest number of distinct words of a list of `n` distinct real
numbers is `F_{n+2} - 2`. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    IsGreatest {k : ℕ | ∃ l : List ℝ, l.length = n ∧ l.Nodup ∧ (words l).ncard = k}
      (Nat.fib (n + 2) - 2) := by
  sorry

end OMA.S_kagey_060_sign_patterns_fibonacci
