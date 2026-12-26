import Mathlib

/-!
# The needle sequence 3, 6, 10, 15, 24, ...: where it could reach a power of two

Source: problem needle-sum-of-odd-part,
https://wiki.bbchallenge.org/wiki/1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB

For x = 2^p * m with m odd, g(x) = x + p + (m+3)/2, and the iteration from 3 stops at a power of
two. The problem asks whether it ever stops. This file states a PARTIAL result. First, it stops if
and only if some term x satisfies 9 x + 28 = 2^(6 i + 6) with i >= 1 or 17 x + 72 = 2^(8 i + 10).
In particular the term before a power of two is 4 m or 8 m with m odd. Second, it does not stop in
the first 3000 steps. Whether it ever stops remains open.
The definitions of `Halts`, `v2` and `needle3` are those of the problem.
-/

namespace OMA.S_needle_sum_of_odd_part

/-- A partial map halts from `s` when some finite number of steps reaches `none`. -/
def Halts {S : Type} (f : S → Option S) (s : S) : Prop :=
  ∃ n : Nat, Nat.rec (motive := fun _ => Option S) (some s) (fun _ o => o.bind f) n = none

def v2 (n : Nat) : Nat := if h : n = 0 ∨ n % 2 = 1 then 0 else v2 (n / 2) + 1
termination_by n
decreasing_by omega

def needle3 (x : Nat) : Option Nat :=
  let p := v2 x
  if x / 2 ^ p = 1 then none else some (x + p + (x / 2 ^ p + 3) / 2)

/-- The state after `n` steps from 3: `some x` if the sequence has a term number `n`, equal to
`x`, and `none` if it stopped before. -/
def term (n : Nat) : Option Nat :=
  Nat.rec (motive := fun _ => Option Nat) (some 3) (fun _ o => o.bind needle3) n

theorem main :
    (Halts needle3 3 ↔ ∃ n x : Nat, term n = some x ∧
      ((∃ i : Nat, 1 ≤ i ∧ 9 * x + 28 = 2 ^ (6 * i + 6)) ∨
        (∃ i : Nat, 17 * x + 72 = 2 ^ (8 * i + 10)))) ∧
    ∀ n : Nat, n ≤ 3000 → term n ≠ none := by
  sorry

end OMA.S_needle_sum_of_odd_part
