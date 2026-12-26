import Mathlib

/-!
Source: https://mathoverflow.net/questions/242034
Credit: @Kay0k1

Group-theoretic constraint behind the question (Jordan): a finite group acting transitively on a finite set with at least 2 elements contains an element with no fixed point. Consequence for A(u) acting on the irreducible components of a Springer fiber: if every element of A(u) stabilizes some component, then A(u) cannot permute the components transitively unless the fiber is irreducible. Proved via the Burnside orbit-counting formula. Scope: pure finite group action statement; Springer fibers, the group A(u) and the answer to the question itself are not formalized.
-/

namespace OMA.S_mo_242034

theorem main :
  ∀ (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X],
    MulAction.IsPretransitive G X → 2 ≤ Fintype.card X → ∃ g : G, ∀ x : X, g • x ≠ x := by
  sorry

end OMA.S_mo_242034
