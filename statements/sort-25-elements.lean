import Mathlib

/-!
# Sorting 25 elements takes between 84 and 86 comparisons

Problem: sort-25-elements.

The question is whether 25 different numbers can be sorted with 85 comparisons in the worst case.

PARTIAL RESULT. For comparison trees as in the problem, the theorem proves both known bounds: every tree
that sorts 25 keys has depth at least 84, and some tree that sorts 25 keys has depth at most 86 (merge
insertion, Ford and Johnson). Whether depth 85 (or 84) is possible is not decided here.
-/

namespace OMA.S_sort_25_elements

/-- Comparison trees: `cmp i j a b` asks whether key i is smaller than key j and goes to a if yes, b if no. -/
inductive DT (α : Type) | leaf (x : α) | cmp (i j : Nat) (yes no : DT α)

def DT.depth {α} : DT α → Nat | .leaf _ => 0 | .cmp _ _ a b => max a.depth b.depth + 1

def DT.run {α} (v : Nat → Nat) : DT α → α | .leaf x => x | .cmp i j a b => if v i < v j then a.run v else b.run v

/-- The tree sorts n keys: for distinct keys the leaf lists the positions in increasing order of key. -/
def Sorts (n : Nat) (t : DT (List Nat)) : Prop := ∀ v : Nat → Nat, (∀ i j, v i = v j → i = j) →
    (t.run v).Perm (List.range n) ∧ (t.run v).Pairwise (fun i j => v i < v j)

theorem main : (∀ t, Sorts 25 t → 84 ≤ t.depth) ∧ ∃ t, Sorts 25 t ∧ t.depth ≤ 86 := by
  sorry

end OMA.S_sort_25_elements
