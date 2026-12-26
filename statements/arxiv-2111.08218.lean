import Mathlib

/-!
# On the cubic lattice a tightest trefoil need not have the smallest convex hull

Source: https://arxiv.org/abs/2111.08218
Credit: @Kay0k1

Klotz looks for counterexamples to the conjecture that the ideal form of a knot, which minimizes the length under a no-overlap
constraint, also minimizes the volume of the convex hull.

main gives such an example for knots on the cubic lattice, where the no-overlap constraint is self-avoidance. K24 is a
trefoil with 24 steps, the minimal number for a nontrivial knot (theorem of Diao, quoted). K26 is obtained from K24 by explicit local
moves which do not change the knot type. It is longer, but its convex hull has a smaller volume.
-/

namespace OMA.S_arxiv_2111_08218

open MeasureTheory

/-- Points of the cubic lattice. -/
abbrev Pt := ℤ × ℤ × ℤ

/-- The l^1 distance of two lattice points. -/
def dist1 (p q : Pt) : ℤ := |p.1 - q.1| + |p.2.1 - q.2.1| + |p.2.2 - q.2.2|

/-- A lattice polygon: the points are distinct, and cyclically consecutive points are neighbours. Its length is the number of points. -/
def IsPolygon (P : List Pt) : Prop := P.Nodup ∧ 4 ≤ P.length ∧ ∀ e ∈ P.zip (P.rotate 1), dist1 e.1 e.2 = 1

/-- Elementary moves: choose another starting point, push an edge across a unit square, push a corner across a unit square.
If both sides are polygons, then the square meets the polygon only in the pushed part, so the knot type does not change. -/
inductive Move : List Pt → List Pt → Prop
  | rotate (P : List Pt) (k : ℕ) : Move P (P.rotate k)
  | edge (a b e : Pt) (L : List Pt) : Move (a :: b :: L) (a :: (a + e) :: (b + e) :: b :: L)
  | corner (a b c : Pt) (L : List Pt) : Move (a :: b :: c :: L) (a :: (a + c - b) :: c :: L)

/-- P and Q are joined by a finite sequence of elementary moves and their inverses, through lattice polygons. -/
def SameKnot (P Q : List Pt) : Prop := Relation.EqvGen (fun P Q => IsPolygon P ∧ IsPolygon Q ∧ Move P Q) P Q

/-- A lattice point as a point of space. -/
def toR (p : Pt) : Fin 3 → ℝ := ![p.1, p.2.1, p.2.2]

/-- The volume of the convex hull of a polygon. -/
noncomputable def hullVolume (P : List Pt) : ENNReal := volume (convexHull ℝ (toR '' {p | p ∈ P}))

/-- A trefoil with 24 steps. -/
def K24 : List Pt :=
  [(0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 3), (1, 1, 3), (2, 1, 3), (2, 1, 2), (2, 1, 1), (2, 1, 0),
   (1, 1, 0), (0, 1, 0), (0, 1, 1), (0, 1, 2), (1, 1, 2), (1, 0, 2), (1, 0, 3), (1, 0, 4), (1, 1, 4),
   (1, 2, 4), (1, 2, 3), (1, 2, 2), (1, 2, 1), (1, 1, 1), (1, 0, 1)]

/-- A trefoil with 26 steps. -/
def K26 : List Pt :=
  [(1, 1, 2), (1, 1, 1), (1, 1, 0), (0, 1, 0), (0, 0, 0), (0, -1, 0), (0, -1, 1), (0, -1, 2), (0, 0, 2),
   (1, 0, 2), (1, 0, 3), (1, 1, 3), (1, 2, 3), (1, 2, 2), (1, 2, 1), (0, 2, 1), (0, 1, 1), (0, 0, 1),
   (1, 0, 1), (1, -1, 1), (1, -1, 2), (1, -1, 3), (0, -1, 3), (0, 0, 3), (0, 1, 3), (0, 1, 2)]

theorem main :
    IsPolygon K24 ∧ IsPolygon K26 ∧ SameKnot K24 K26 ∧
    K24.length = 24 ∧ K26.length = 26 ∧
    ENNReal.ofReal 8 ≤ hullVolume K24 ∧ hullVolume K26 ≤ ENNReal.ofReal (47 / 6) ∧
    -- the longer polygon has the smaller hull
    hullVolume K26 < hullVolume K24 := by
  sorry

end OMA.S_arxiv_2111_08218
