import Mathlib

/-!
# Selecting the k-th smallest of n numbers: the leaf-counting lower bound, and 22 for the 8th of 16

Problem: select-8th-of-16. Is the least worst-case number of comparisons that finds the 8th smallest of 16
numbers equal to 28 or 29?

PARTIAL RESULT, weaker than the known bound 28. For comparison trees as in the problem the theorem proves
the general bound of Fussenegger and Gabow: a tree of depth d that finds the k-th smallest of n keys
satisfies C(n, k-1) * 2^(n-k) <= 2^d. For the 8th of 16 this gives d at least 22. The choice between
28 and 29 is not decided here.
-/

namespace OMA.S_select_8th_of_16

/-- Comparison trees: `cmp i j a b` asks whether key i is smaller than key j and goes to a if yes, b if no. -/
inductive DT (α : Type) | leaf (x : α) | cmp (i j : Nat) (yes no : DT α)

def DT.depth {α} : DT α → Nat | .leaf _ => 0 | .cmp _ _ a b => max a.depth b.depth + 1

def DT.run {α} (v : Nat → Nat) : DT α → α | .leaf x => x | .cmp i j a b => if v i < v j then a.run v else b.run v

/-- The tree finds the k-th smallest of n keys (k = 1 is the minimum). -/
def Selects (k n : Nat) (t : DT Nat) : Prop := ∀ v : Nat → Nat, (∀ i j, v i = v j → i = j) →
    t.run v < n ∧ ((List.range n).filter fun j => j < n ∧ v j < v (t.run v)).length + 1 = k

theorem main : (∀ (k n : Nat) (t : DT Nat), 1 ≤ k → k ≤ n → Selects k n t →
      n.choose (k - 1) * 2 ^ (n - k) ≤ 2 ^ t.depth) ∧
    ∀ t : DT Nat, Selects 8 16 t → 22 ≤ t.depth := by
  sorry

end OMA.S_select_8th_of_16
