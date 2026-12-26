import Mathlib

/-!
# Zipper unfoldings: all right prisms over convex polygons

Source: problem e-topp77-zipper, https://topp.openproblem.net/p77

The problem asks whether every convex polyhedron can be cut along one path through all its
vertices and unfolded into one planar polygon without overlap. This file states a PARTIAL result:
it is so for every right prism over a strictly convex polygon with n >= 3 vertices, and there the
path can be taken along edges. The general case stays open.

A convex polyhedron is given by its set W of vertices. A facet is given by its set of vertices.
An unfolding places every facet in the plane by a map of its vertices that preserves distances.
-/

namespace OMA.S_e_topp77_zipper

abbrev P3 := ℝ × ℝ × ℝ
abbrev P2 := ℝ × ℝ

/-- Squared Euclidean distance in space. -/
def sq3 (p q : P3) : ℝ := (p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2

/-- Squared Euclidean distance in the plane. -/
def sq2 (p q : P2) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- `F` is the vertex set of a facet: the vertices on a supporting plane, not all on one line. -/
def IsFacet (W F : Set P3) : Prop :=
  ∃ a b c d : ℝ, ¬ (a = 0 ∧ b = 0 ∧ c = 0) ∧
    (∀ p ∈ W, a * p.1 + b * p.2.1 + c * p.2.2 ≤ d) ∧
    F = {p | p ∈ W ∧ a * p.1 + b * p.2.1 + c * p.2.2 = d} ∧ ¬ Collinear ℝ F

/-- Two vertices span an edge if they are different and lie in two different facets. -/
def IsEdge (W : Set P3) (p q : P3) : Prop :=
  p ≠ q ∧ ∃ F G, IsFacet W F ∧ IsFacet W G ∧ F ≠ G ∧ p ∈ F ∧ q ∈ F ∧ p ∈ G ∧ q ∈ G

/-- `p` is followed directly by `q` in the list. -/
def Consec (l : List P3) (p q : P3) : Prop := ∃ s t, l = s ++ p :: q :: t

/-- The polyhedron with vertex set `W` has a zipper unfolding along edges: there is a path of
edges through every vertex exactly once, and a placement of the facets in the plane such that each
facet keeps its distances, two facets that share an edge not on the path stay joined along that
edge, and different facets have disjoint interiors. -/
def HasEdgeZipper (W : Set P3) : Prop :=
  ∃ path : List P3, path.Nodup ∧ (∀ p, p ∈ path ↔ p ∈ W) ∧
    (∀ p q, Consec path p q → IsEdge W p q) ∧
    ∃ place : Set P3 → P3 → P2,
      (∀ F, IsFacet W F → ∀ p ∈ F, ∀ q ∈ F, sq2 (place F p) (place F q) = sq3 p q) ∧
      (∀ F G, IsFacet W F → IsFacet W G → F ≠ G → ∀ p q, p ≠ q → p ∈ F → q ∈ F → p ∈ G → q ∈ G →
        ¬ Consec path p q → ¬ Consec path q p →
        place F p = place G p ∧ place F q = place G q) ∧
      (∀ F G, IsFacet W F → IsFacet W G → F ≠ G →
        Disjoint (interior (convexHull ℝ (place F '' F)))
          (interior (convexHull ℝ (place G '' G))))

/-- Twice the signed area of the triangle `a b c`; positive if `c` is to the left of `a b`. -/
def area2 (a b c : P2) : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- `v 0, ..., v (n-1)` are the vertices of a strictly convex polygon in counterclockwise order
(and `v n = v 0`): every other vertex is strictly to the left of each side. -/
def ConvexPolygon (n : ℕ) (v : ℕ → P2) : Prop :=
  3 ≤ n ∧ v n = v 0 ∧
    ∀ i < n, ∀ j < n, j ≠ i → j ≠ (i + 1) % n → 0 < area2 (v i) (v (i + 1)) (v j)

/-- The vertices of the right prism of height `h` over the polygon. -/
def prismVertices (n : ℕ) (v : ℕ → P2) (h : ℝ) : Set P3 :=
  {p | ∃ i < n, (p.1, p.2.1) = v i ∧ (p.2.2 = 0 ∨ p.2.2 = h)}

theorem main : ∀ (n : ℕ) (v : ℕ → P2) (h : ℝ), ConvexPolygon n v → 0 < h →
    HasEdgeZipper (prismVertices n v h) := by
  sorry

end OMA.S_e_topp77_zipper
