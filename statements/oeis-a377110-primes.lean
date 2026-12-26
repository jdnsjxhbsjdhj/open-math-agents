import Mathlib

namespace OMA.S_oeis_a377110_primes

/-- OEIS A377110: coefficient of `√2` in `(2 + √2 + √3)^n`, given by the
4-term linear recurrence with signature `(8, -14, -8, 23)` and initial
terms `0, 1, 4, 23`. -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 4
  | 3 => 23
  | n + 4 => 8 * a (n + 3) - 14 * a (n + 2) - 8 * a (n + 1) + 23 * a n

/-- Successive differences of an index sequence `k : ℕ → ℕ`. -/
def gap (k : ℕ → ℕ) (j : ℕ) : ℕ :=
  k (j + 1) - k j

/-- Every prime divides `a n` for infinitely many `n`, and the gap sequence
of the strictly increasing enumeration of `{n | (p : ℤ) ∣ a n}` is eventually
periodic. -/
theorem main :
    ∀ p : ℕ, Nat.Prime p →
      Set.Infinite {n : ℕ | (p : ℤ) ∣ a n} ∧
      ∃ k : ℕ → ℕ,
        StrictMono k ∧
        (∀ n : ℕ, (p : ℤ) ∣ a n ↔ ∃ j : ℕ, k j = n) ∧
        ∃ N d : ℕ, 0 < d ∧ ∀ j : ℕ, N ≤ j → gap k (j + d) = gap k j := by
  sorry

end OMA.S_oeis_a377110_primes
