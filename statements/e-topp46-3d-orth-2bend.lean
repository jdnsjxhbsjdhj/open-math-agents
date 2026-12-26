import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Three-dimensional orthogonal graph drawings with at most two bends per edge

Source: The Open Problems Project, problem 46, https://topp.openproblem.net/p46
Catalogue: https://lefttosolve.com/cs/p/e-topp46-3d-orth-2bend

Each edge is represented by the lattice points on one, two or three links.
These points detect all intersections. Perpendicular links can meet only at
an integer point, and collinear links that overlap share a lattice point.
There is no bound on the grid coordinates or the lengths of links.
-/

namespace OMA.S_e_topp46_3d_orth_2bend

abbrev Point := Fin 3 → Int

/-- A nonzero link parallel to axis i, with either sign of displacement. -/
def Along (a b : Point) (i : Fin 3) : Prop :=
  a i ≠ b i ∧ ∀ j, j ≠ i → a j = b j

/-- For axis-aligned endpoints, all lattice points of the closed link. -/
def segment (a b : Point) : Set Point :=
  {p | ∀ i, min (a i) (b i) ≤ p i ∧ p i ≤ max (a i) (b i)}

/-- A simple path from a to b with zero, one or two bends.
Consecutive links on different axes meet only at their shared bend.
The first and third links may be parallel, but must be disjoint. -/
def Route (a b : Point) (points : Set Point) : Prop :=
  (∃ i, Along a b i ∧ points = segment a b) ∨
  (∃ c i j, Along a c i ∧ Along c b j ∧ i ≠ j ∧
    points = segment a c ∪ segment c b) ∨
  (∃ c d i j k, Along a c i ∧ Along c d j ∧ Along d b k ∧ i ≠ j ∧ j ≠ k ∧
    Disjoint (segment a c) (segment d b) ∧
    points = segment a c ∪ segment c d ∪ segment d b)

/-- Orient each undirected edge once, from the smaller label to the larger.
No route passes through another vertex. Two distinct routes may meet only
at the position of a vertex incident to both edges. -/
def Drawing {n : Nat} (G : SimpleGraph (Fin n)) (pos : Fin n → Point)
    (path : Fin n → Fin n → Set Point) : Prop :=
  Function.Injective pos ∧
  ∀ u v, u < v → G.Adj u v →
    Route (pos u) (pos v) (path u v) ∧
    (∀ w, pos w ∈ path u v → w = u ∨ w = v) ∧
    ∀ s t, s < t → G.Adj s t → (u, v) ≠ (s, t) →
      ∀ p, p ∈ path u v → p ∈ path s t →
        ∃ w, (w = u ∨ w = v) ∧ (w = s ∨ w = t) ∧ p = pos w

/-- Does every finite simple graph of maximum degree at most six admit
such a drawing in the cubic lattice? -/
theorem main :
    ∀ (n : Nat) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.maxDegree ≤ 6 → ∃ pos path, Drawing G pos path := by
  sorry

end OMA.S_e_topp46_3d_orth_2bend
