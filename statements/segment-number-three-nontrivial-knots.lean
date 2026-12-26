import Mathlib

/-!
# Every non-trivial knot has segment number three

Source: https://arxiv.org/abs/2611.29175 (Makoto Ozawa, Definition 1.1 and Conjecture 1.6)
Credit: @Pampasgras

Cut a diagram of a knot `K` at `m` points that are not crossings into `m` arcs, the segments. This is an `m`-segment
presentation of `K` when no segment crosses itself and, for every two segments, one of them passes over the other at all of
their common crossings (possibly there are none). The segment number `s(K)` is the least such `m`, over all diagrams of
`K`. The source recalls that the trivial knot has `s = 1` and that `s(K) ≥ 3` for every non-trivial knot, proves
`s(K) = 3` for every non-trivial two-bridge knot, and conjectures `s(K) = 3` for every non-trivial knot; `main` states
this conjecture.

Conventions.

* Knots are tame. A tame knot in the three-sphere is ambient isotopic to a simple closed polygon in `ℝ³`, the three-sphere
  without a point off the knot; `Polygon` is such a polygon, and `main` speaks of all of them.
* Diagrams. The source draws them on the two-sphere and takes them polygonal; a point of the sphere off the diagram can
  be put at infinity. A diagram of `K` is a polygon `P` that is ambient isotopic to `K` and whose projection to the plane
  of the first two coordinates is regular: every double point has exactly two preimages, both in the interior of an
  edge, and the two edges cross transversally there. The third coordinate tells which strand passes over.
* Cut points. The cut points lie off the crossings, so each of them can be made a vertex of `P` by subdividing an edge (a
  vertex may lie on the straight line between its neighbours), and the numbering of the vertices can start at one of
  them. The segments are then blocks of consecutive edges, given by a monotone surjection `seg` from the edges
  `0, …, n - 1` onto the numbers `0, …, m - 1`. For `m = 1` the only segment is the whole curve, cut at one point.
* The condition on two segments is a condition on the pair, not on each crossing: which of the two is above may not change
  from one common crossing to another.
* A knot is trivial when it is ambient isotopic to a round circle.
-/

namespace OMA.S_segment_number_three_nontrivial_knots

/-- Euclidean three-space. The first two coordinates give the projection, the third one is the height. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A knot, given as a simple closed polygon: the vertices are listed in cyclic order (`finRotate` is the cyclic
successor) and the half-open edges, which count every vertex once, are traversed without self-intersection. -/
structure Polygon where
  n : ℕ
  pos : 0 < n
  vertex : Fin n → Space
  embedded : Function.Injective fun p : Fin n × Set.Ico (0 : ℝ) 1 =>
    AffineMap.lineMap (vertex p.1) (vertex (finRotate n p.1)) (p.2 : ℝ)

/-- A position on the knot: an edge and a parameter in `[0, 1)`. Parameter `0` is the first vertex of the edge. -/
abbrev Polygon.Position (K : Polygon) := Fin K.n × Set.Ico (0 : ℝ) 1

/-- The point of space at a position. -/
noncomputable def Polygon.point (K : Polygon) (p : K.Position) : Space :=
  AffineMap.lineMap (K.vertex p.1) (K.vertex (finRotate K.n p.1)) (p.2 : ℝ)

/-- The knot as a subset of space. -/
def Polygon.carrier (K : Polygon) : Set Space := Set.range K.point

/-- The direction of edge `i`. -/
noncomputable def Polygon.edge (K : Polygon) (i : Fin K.n) : Space :=
  K.vertex (finRotate K.n i) - K.vertex i

/-- `A` and `B` are ambient isotopic: a level-preserving homeomorphism of `[0, 1] × ℝ³` starts at the identity and
ends with a map that takes `A` onto `B`. -/
def AmbientIsotopic (A B : Set Space) : Prop :=
  ∃ H : (unitInterval × Space) ≃ₜ (unitInterval × Space),
    (∀ p, (H p).1 = p.1) ∧ (∀ x, H (0, x) = (0, x)) ∧ (fun x => (H (1, x)).2) '' A = B

/-- The knot is trivial: it is ambient isotopic to the unit circle of the plane at height zero. -/
def Polygon.IsTrivial (K : Polygon) : Prop :=
  AmbientIsotopic K.carrier {x | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0}

/-- The knot at `p` and at `q` projects to the same point of the plane. -/
def Polygon.SameShadow (K : Polygon) (p q : K.Position) : Prop :=
  K.point p 0 = K.point q 0 ∧ K.point p 1 = K.point q 1

/-- The determinant of the projections of two vectors; it is non-zero when they are linearly independent. -/
def planarDet (a b : Space) : ℝ := a 0 * b 1 - a 1 * b 0

/-- The projection is regular, so the polygon is a knot diagram: each double point lies in the interior of two edges that
cross transversally, and no third position projects to it. -/
def Polygon.IsDiagram (K : Polygon) : Prop :=
  ∀ p q : K.Position, p ≠ q → K.SameShadow p q →
    0 < (p.2 : ℝ) ∧ 0 < (q.2 : ℝ) ∧ planarDet (K.edge p.1) (K.edge q.1) ≠ 0 ∧
      ∀ r : K.Position, K.SameShadow r p → r = p ∨ r = q

/-- There is a crossing at which the knot at `p` passes over the knot at `q`. -/
def Polygon.Over (K : Polygon) (p q : K.Position) : Prop :=
  K.SameShadow p q ∧ K.point q 2 < K.point p 2

/-- The diagram `K`, cut into the `m` blocks of edges on which `seg` is constant, is an `m`-segment presentation. -/
def Polygon.IsSegmentPresentation (K : Polygon) {m : ℕ} (seg : Fin K.n → Fin m) : Prop :=
  K.IsDiagram ∧ Monotone seg ∧ Function.Surjective seg ∧
    (∀ p q : K.Position, p ≠ q → seg p.1 = seg q.1 → ¬ K.SameShadow p q) ∧
    ∀ i j : Fin m, i ≠ j →
      (∀ p q : K.Position, seg p.1 = i → seg q.1 = j → K.SameShadow p q → K.Over p q) ∨
      (∀ p q : K.Position, seg p.1 = i → seg q.1 = j → K.SameShadow p q → K.Over q p)

/-- The segment number `s(K)`: the least `m` such that a diagram of `K` is an `m`-segment presentation. -/
noncomputable def Polygon.segmentNumber (K : Polygon) : ℕ :=
  sInf {m | ∃ (P : Polygon) (seg : Fin P.n → Fin m),
    AmbientIsotopic K.carrier P.carrier ∧ P.IsSegmentPresentation seg}

/-- Conjecture 1.6 of the source: every non-trivial knot has segment number three. -/
theorem main : ∀ K : Polygon, ¬ K.IsTrivial → K.segmentNumber = 3 := by
  sorry

end OMA.S_segment_number_three_nontrivial_knots
