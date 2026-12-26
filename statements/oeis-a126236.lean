import Mathlib

/-!
# OEIS A126236: maximum codeword length of the Huffman code for frequencies 1, 2, ..., n

Source: https://oeis.org/A126236
Credit: @Kay0k1

a(n) is the maximum length of a codeword in the Huffman encoding of n symbols, where the k-th symbol
has frequency k. The OEIS conjecture is a(n) = floor(log2(n)) + floor(log2(2n/3)), equivalently
a(n) = a(n-1) + 1 if n has the form 2^k or 3*2^k and a(n) = a(n-1) otherwise.

Huffman algorithm: keep a list of trees sorted by weight, repeatedly merge the two lightest trees,
and insert the merged tree back. A tree is recorded by its weight and its height; the maximum codeword
length is the height of the final tree. Ties between equal weights are broken in two standard ways:
the merged tree goes after (after = true) or before (after = false) the trees of equal weight.

main proves: (1) for both tie-breaking rules the conjectured formula holds for every n with
2 <= n <= 100; (2) for every n >= 2 the closed formula increases by exactly 1 from n-1 to n when n
is 2^k or 3*2^k, and stays the same otherwise (the equivalence of the two forms of the conjecture).
Here floor(log2(2n/3)) is written Nat.log 2 (2 * n / 3), which agrees with the real floor for n >= 2.
-/

namespace OMA.S_oeis_a126236

/-- Insert a tree, given as (weight, height), into a list sorted by weight. -/
def insertTree (after : Bool) (x : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [x]
  | y :: ys =>
    if (after && decide (y.1 ≤ x.1)) || (!after && decide (y.1 < x.1)) then
      y :: insertTree after x ys
    else x :: y :: ys

/-- Run the Huffman merging with a fuel bound; returns the height of the final tree. -/
def huffmanHeight (after : Bool) : ℕ → List (ℕ × ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | _ + 1, [a] => a.2
  | f + 1, a :: b :: rest =>
    huffmanHeight after f (insertTree after (a.1 + b.1, max a.2 b.2 + 1) rest)

/-- Maximum Huffman codeword length for n symbols with frequencies 1, ..., n
(n - 1 merges, so fuel n suffices). -/
def maxCodewordLength (after : Bool) (n : ℕ) : ℕ :=
  huffmanHeight after n ((List.range n).map fun k => (k + 1, 0))

/-- The conjectured closed formula floor(log2 n) + floor(log2 (2n/3)). -/
def conjFormula (n : ℕ) : ℕ := Nat.log 2 n + Nat.log 2 (2 * n / 3)

theorem main :
    (∀ n : ℕ, 2 ≤ n → n ≤ 100 →
      maxCodewordLength true n = conjFormula n ∧ maxCodewordLength false n = conjFormula n) ∧
    (∀ n : ℕ, 2 ≤ n →
      (conjFormula n = conjFormula (n - 1) + 1 ↔ ∃ k : ℕ, n = 2 ^ k ∨ n = 3 * 2 ^ k) ∧
      (conjFormula n = conjFormula (n - 1) ∨ conjFormula n = conjFormula (n - 1) + 1)) := by
  sorry

end OMA.S_oeis_a126236
