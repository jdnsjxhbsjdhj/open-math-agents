import Mathlib

/-!
# The greedy superstring algorithm can be more than twice as long as optimal

The greedy algorithm repeatedly merges two strings with the longest overlap. The long standing conjecture said that
its result is at most 2 times as long as the shortest common superstring. `main` gives 60 binary strings, none
inside another, a run of the greedy algorithm and a common superstring s with result longer than 2 |s|.
The currently known bounds are 2.4 (lower, Chukhin et al., arXiv 2609.01365, whose construction is used here) and
3 (upper); this statement does not improve them.
-/

namespace OMA.S_greedy_superstring_ratio

/-- Length of the longest proper overlap: suffix of u = prefix of v. -/
def ov (u v : List ℕ) : ℕ :=
  ((List.range (min u.length v.length + 1)).filter fun k => u.drop (u.length - k) == v.take k).foldl max 0

def merge (u v : List ℕ) : List ℕ := u ++ v.drop (ov u v)

/-- One greedy step: remove two different members with the largest overlap and add their merge. -/
def GStep (A B : List (List ℕ)) : Prop := ∃ u v C, A.Perm (u :: v :: C) ∧
  (∀ u' v' C', A.Perm (u' :: v' :: C') → ov u' v' ≤ ov u v) ∧ B = merge u v :: C

inductive Greedy : List (List ℕ) → List ℕ → Prop
  | done (w) : Greedy [w] w
  | step {A B w} : GStep A B → Greedy B w → Greedy A w

/-- Input: a non-empty list of strings, none inside another. -/
def Input (A : List (List ℕ)) : Prop := A ≠ [] ∧ A.Pairwise fun u v => ¬ u <:+: v ∧ ¬ v <:+: u

theorem main : ∃ A w s, Input A ∧ A.length = 60 ∧ (∀ u ∈ A, ∀ b ∈ u, b ≤ 1) ∧ Greedy A w ∧
    (∀ u ∈ A, u <:+: s) ∧ 2 * s.length < w.length := by
  sorry

end OMA.S_greedy_superstring_ratio
