import Mathlib

namespace OMA.S_mo_325225

/- A closed 1-dimensional cubical complex with n vertices and n edges: edge k joins vertex k to vertex k+1. -/
def ends (n : ℕ) (k : ZMod n) : Finset (ZMod n) := {k, k + 1}

/- Gluing relation: the end of interval k is the start of interval k+1. -/
def Glue (n : ℕ) (p q : Fin n × unitInterval) : Prop :=
  (p.2 : ℝ) = 1 ∧ (q.2 : ℝ) = 0 ∧ q.1.val = (p.1.val + 1) % n

/- Geometric realization of the cycle of n unit intervals. -/
def Realization (n : ℕ) : Type := Quot (Glue n)

instance (n : ℕ) : TopologicalSpace (Realization n) := inferInstanceAs (TopologicalSpace (Quot (Glue n)))

/- One dimensional bubble move: k edges of the boundary of a square (1, 2 or 3 of them) are replaced by the other 4 - k edges. -/
def Move (n m : ℕ) : Prop := 3 ≤ n ∧ 3 ≤ m ∧ ∃ k, 1 ≤ k ∧ k ≤ 3 ∧ m + k = n + (4 - k)

theorem main :
    (∀ n : ℕ, 3 ≤ n → Function.Injective (ends n)) ∧
    (∀ n : ℕ, 3 ≤ n → Nonempty (Realization n ≃ₜ Circle)) ∧
    (∀ n m : ℕ, Nonempty (SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph m) → n = m) ∧
    (∀ n m : ℕ, 3 ≤ n → 3 ≤ m → (Relation.EqvGen Move n m ↔ n % 2 = m % 2)) := by
  sorry

end OMA.S_mo_325225
