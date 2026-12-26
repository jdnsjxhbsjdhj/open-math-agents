import Mathlib

namespace OMA.S_oeis_a205301

/-- Primes in the half-open interval (x/2, x]. -/
def primeWindow (x : ℕ) : Finset ℕ :=
  (Nat.primesLE x).filter (fun p => x / 2 < p)

/-- A104272. The prime counts at a real endpoint depend only on its floor. -/
def IsRamanujanPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ r : ℕ, IsLeast {a : ℕ | ∀ x ≥ a, r + 1 ≤ (primeWindow x).card} p

/-- A204814 at k, with each unordered pair summing to 2k indexed by its smaller term. -/
noncomputable def partitions (k : ℕ) : ℕ := by
  classical
  exact ((Finset.range (k + 1)).filter fun p =>
    IsRamanujanPrime p ∧ IsRamanujanPrime (2 * k - p)).card

/-- The first index passing the exponential obstruction for n representations. -/
noncomputable def lowerBound (n : ℕ) : ℕ :=
  sInf {k : ℕ | (k + 1) ^ n < 2 ^ k}

/-- An increasing lower bound for A205301 wherever the last occurrence exists.
The obstruction also applies to every positive index of A204814. -/
theorem main :
    StrictMono lowerBound ∧
    (∀ n : ℕ, n * Nat.log 2 (2 * n + 1) < lowerBound n) ∧
    (∀ k : ℕ, 0 < k → (k + 1) ^ partitions k < 2 ^ k) ∧
    ∀ n k : ℕ, IsGreatest {m : ℕ | 0 < m ∧ partitions m = n} k → lowerBound n ≤ k := by sorry

end OMA.S_oeis_a205301
