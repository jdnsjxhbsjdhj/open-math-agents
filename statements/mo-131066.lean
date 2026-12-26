import Mathlib

namespace OMA.S_mo_131066

/-!
# Combinatorial cell-complex metric neighborhoods B_l(Y) and closure stability

Source: https://mathoverflow.net/q/131066 (question body defines the facet-adjacency distance on
the cells of a regular cell decomposition of a manifold M, and defines B_l(Y) as the closure of
the union of all cells at distance at most l from some element of Y, noting B_0(Y) is the closure
of Y and B_l(Y) is a sub-cell-complex).

Formalized here for any set of cells C with a partial order le (modeling the face/facet relation
a <= b, i.e., a lies in the closure of b) and any symmetric adjacency relation adj : C -> C -> Prop
(modeling distance-1 facet steps):
(1) exact B_0(Y) = cl(Y), monotonicity in both Y and l, and inflation Y subseteq cl(Y) subseteq B_l(Y);
(2) exact subcomplex (closure-stability) property: cl(B_l(Y)) = B_l(Y) for every l : N and Y;
(3) exact union distributivity: B_l(Y1 union Y2) = B_l(Y1) union B_l(Y2) and B_l(empty) = empty;
(4) exact semigroup law for the pure metric r-neighborhood graphBall:
    graphBall adj l1 (graphBall adj l2 Y) = graphBall adj (l1 + l2) Y;
(5) exact finiteness stabilization: if C is finite, then whenever graphBall adj l Y =
    graphBall adj (l + 1) Y we have graphBall adj m Y = graphBall adj l Y and
    combBall le adj m Y = combBall le adj l Y for all m >= l, and for every Y on finite C there
    exists l <= Fintype.card C with graphBall adj l Y = graphBall adj (l + 1) Y!

Not formalized: contractibility of B_l(Y) onto B_0(Y) for sufficiently fine cell decompositions.

Credit: @yhay81
-/

universe u

def cellCl {C : Type u} (le : C → C → Prop) (S : Set C) : Set C :=
  { a : C | ∃ b ∈ S, le a b }

def graphBall {C : Type u} (adj : C → C → Prop) : ℕ → Set C → Set C
  | 0, Y => Y
  | l + 1, Y => graphBall adj l Y ∪ { b : C | ∃ a ∈ graphBall adj l Y, adj a b }

def combBall {C : Type u} (le adj : C → C → Prop) (l : ℕ) (Y : Set C) : Set C :=
  cellCl le (graphBall adj l Y)

theorem main : ∀ (C : Type u) (le adj : C → C → Prop), (∀ a, le a a) → (∀ a b c, le a b → le b c → le a c) → (∀ (l : ℕ) (Y : Set C), combBall le adj 0 Y = cellCl le Y ∧ Y ⊆ cellCl le Y ∧ cellCl le Y ⊆ combBall le adj l Y ∧ cellCl le (combBall le adj l Y) = combBall le adj l Y) ∧ (∀ (l1 l2 : ℕ) (Y1 Y2 : Set C), Y1 ⊆ Y2 → l1 ≤ l2 → combBall le adj l1 Y1 ⊆ combBall le adj l2 Y2) ∧ (∀ (l : ℕ) (Y1 Y2 : Set C), combBall le adj l (Y1 ∪ Y2) = combBall le adj l Y1 ∪ combBall le adj l Y2 ∧ combBall le adj l ∅ = ∅) ∧ (∀ (l1 l2 : ℕ) (Y : Set C), graphBall adj l1 (graphBall adj l2 Y) = graphBall adj (l1 + l2) Y) ∧ (∀ [Fintype C] (Y : Set C), (∀ l : ℕ, graphBall adj l Y = graphBall adj (l + 1) Y → ∀ m : ℕ, l ≤ m → graphBall adj m Y = graphBall adj l Y ∧ combBall le adj m Y = combBall le adj l Y) ∧ ∃ l ≤ Fintype.card C, graphBall adj l Y = graphBall adj (l + 1) Y) := by sorry

end OMA.S_mo_131066
