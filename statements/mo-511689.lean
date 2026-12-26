import Mathlib

/-!
# Iterated true stages carry iterated trees with true paths, at all finite levels

Source: https://mathoverflow.net/questions/511689
Credit: @Kay0k1

The post asks how the frameworks for iterated priority arguments are related, for example the iterated trees of Lempp and Lerman and the
true stages of Montalbán.  main gives one direction of a dictionary at the finite levels.

The data is a family g of functions: g n s is the element which enters at the stage s the set which is enumerated at level n.  From g one
defines orders le g n on the stages (s looks n-true at t), and the set TrueStage g n of the n-true stages.  Level 0 is the usual order.
A stage s looks (n+1)-true at t if it looks n-true at t and no smaller element entered between s and t, along the stages which look
n-true at t.

If g n is injective along le g n for each n, then for each n:
1. le g n is a partial order inside the usual order, the orders are nested, and they satisfy the condition of Montalbán: if
   r ≤_n s ≤_n t and r ≤_(n+1) t, then r ≤_(n+1) s.
2. The stages below a given stage form a chain, so (stages, le g n) is a tree of strategies.
3. The n-true stages are the true path of this tree: they are an infinite chain, closed under predecessors, and each infinite chain is
   contained in them.
4. The true path of level n+1 decides the set enumerated along the true path of level n: if s is (n+1)-true and x ≤ g n s, then x is
   enumerated if and only if it is enumerated at some u ≤_n s.
5. If all g n are primitive recursive, then all the orders le g n are primitive recursive.
-/

namespace OMA.S_mo_511689

/-- The stage s looks n-true at the stage t. -/
def le (g : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, s, t => s ≤ t
  | n + 1, s, t => le g n s t ∧ ∀ u, le g n s u → le g n u t → u ≠ s → g n s < g n u

/-- The set of the n-true stages. -/
def TrueStage (g : ℕ → ℕ → ℕ) : ℕ → Set ℕ
  | 0 => Set.univ
  | n + 1 => {s | s ∈ TrueStage g n ∧ ∀ u ∈ TrueStage g n, s < u → g n s < g n u}

theorem main :
    ∀ g : ℕ → ℕ → ℕ, (∀ n s t, le g n s t → s ≠ t → g n s ≠ g n t) → ∀ n,
      ((∀ s, le g n s s) ∧ (∀ r s t, le g n r s → le g n s t → le g n r t) ∧ (∀ s t, le g n s t → s ≤ t) ∧
        (∀ s t, le g (n + 1) s t → le g n s t) ∧
        (∀ r s t, le g n r s → le g n s t → le g (n + 1) r t → le g (n + 1) r s)) ∧
      (∀ r s t, le g n r t → le g n s t → le g n r s ∨ le g n s r) ∧
      ((TrueStage g n).Infinite ∧
        (∀ s ∈ TrueStage g n, ∀ t ∈ TrueStage g n, s ≤ t → le g n s t) ∧
        (∀ s, ∀ t ∈ TrueStage g n, le g n s t → s ∈ TrueStage g n) ∧
        (∀ H : Set ℕ, H.Infinite → (∀ s ∈ H, ∀ t ∈ H, s ≤ t → le g n s t) → H ⊆ TrueStage g n)) ∧
      (∀ s ∈ TrueStage g (n + 1), ∀ x ≤ g n s, (∃ u ∈ TrueStage g n, g n u = x) ↔ ∃ u, le g n u s ∧ g n u = x) ∧
      ((∀ k, Primrec (g k)) → PrimrecRel (le g n)) := by
  sorry

end OMA.S_mo_511689
