import Mathlib

/-!
# Codimension-`≥ 3` Singular Loci and Poset Height Bounds

Source: https://mathoverflow.net/questions/490904 (question body on finding a
birational `X' → X` in characteristic `p` whose singular locus has
codimension `≥ 3`).

In any preorder `α` (modeling the specialization poset of points of a Noetherian
scheme ordered by `y ≤ x` iff `x` specializes to `y`, where codimension is
`Order.height`):
1. If there exists a strictly ascending chain `p : LTSeries α` of length `3`
   (`p₀ < p₁ < p₂ < p₃`), then `3 ≤ Order.height p.last` (so `{a : α | 3 ≤ Order.height a}`
   is nonempty).
2. Conversely, if `∀ a : α, Order.height a ≤ 2` (modeling a scheme of dimension
   `≤ 2`, such as a surface or curve), then `{a : α | 3 ≤ Order.height a} = ∅`
   and no `LTSeries α` of length `≥ 3` exists (so resolution in codimension `2`
   leaves no singular points!).

What is not formalized: resolution of singularities in codimension `2` or
Cohen–Macaulayfication in positive characteristic.

Credit: @yhay81
-/

namespace OMA.S_mo_490904

theorem main : ∀ (α : Type) [Preorder α], (∀ p : LTSeries α, 3 ≤ p.length → (3 : ℕ∞) ≤ Order.height p.last) ∧ ((∀ a : α, Order.height a ≤ 2) → {a : α | (3 : ℕ∞) ≤ Order.height a} = ∅ ∧ ∀ p : LTSeries α, p.length ≤ 2) := by sorry

end OMA.S_mo_490904
