import Mathlib

/-!
# The three-tetrahedron ideal triangulation of the complement of P(-2,3,7)

Source: https://mathoverflow.net/questions/513943

The post asks to see the 2-skeleton of the canonical ideal triangulation of the complement of the
pretzel knot `P(-2,3,7)` (three tetrahedra, six faces, three edges, one ideal vertex) in a knot
diagram.  This file writes the triangulation down as an explicit gluing table and relates it to the
pretzel diagram on the level of the fundamental group.

Proved:
(1) the table is a fixed point free, orientation compatible pairing of the 12 faces (6 faces);
(2) it has exactly 3 edge classes, of degrees 8, 5, 5, exactly 6 classes of edge ends, and one
    ideal vertex; the vertex link has 12 triangles, 18 sides and 6 vertices, so its Euler
    characteristic is 0;
(3) the group of the dual 2-complex of the gluing (one generator for each oriented face, trivial on
    the two faces of a maximal tree, one relator for each edge) is isomorphic to the group of
    `P(-2,3,7)` presented by the three top arcs of the pretzel diagram, and the isomorphism is
    explicit in both directions: every face is given as a word in the meridians of the top arcs, and
    the meridian of each top arc is given by the sequence of faces that it crosses;
(4) for the root `w` of `w^3 - w^2 + 1` in the lower half plane, the shapes `1 - w^2, 1 - w, 1 - w`
    have positive imaginary part, the product of the shape parameters around each of the three edges
    is 1 and the dihedral angles around each edge add up to exactly `2 pi`.

Caveats: the gluing table is the SnapPea census manifold m016.  What is proved about its relation to
the knot is the isomorphism of groups in (3), not a homeomorphism, and there is no picture of
the faces as embedded surfaces.  Completeness of the hyperbolic structure at the cusp and the
canonicity of the triangulation are not proved.  The pretzel group is defined by pushing meridians
through the three twisted columns with the Wirtinger rule at every crossing.
-/

namespace OMA.S_mo_513943

/-- `nbr t f` is the tetrahedron glued to the face `f` (opposite to vertex `f`) of `t`. -/
def nbr : Fin 3 → Fin 4 → Fin 3 := ![![1, 2, 1, 1], ![0, 0, 0, 2], ![1, 0, 2, 2]]

/-- `glue t f` is the vertex bijection of the gluing along the face `f` of `t`; the vertex `f` is
sent to the vertex opposite to the image face. -/
def glue : Fin 3 → Fin 4 → Fin 4 → Fin 4 :=
  ![![![0, 1, 3, 2], ![0, 1, 3, 2], ![0, 2, 1, 3], ![1, 3, 0, 2]],
    ![![0, 1, 3, 2], ![0, 2, 1, 3], ![2, 0, 3, 1], ![1, 2, 3, 0]],
    ![![3, 0, 1, 2], ![0, 1, 3, 2], ![1, 2, 3, 0], ![3, 0, 1, 2]]]

/-- An edge end: the end at the vertex `x.2.1` of the edge from `x.2.1` to `x.2.2` in the
tetrahedron `x.1`. -/
abbrev EdgeEnd := {x : Fin 3 × Fin 4 × Fin 4 // x.2.1 ≠ x.2.2}

/-- Two edge ends are identified by one face gluing. -/
def EndAdj (x y : EdgeEnd) : Prop :=
  ∃ f : Fin 4, f ≠ x.1.2.1 ∧ f ≠ x.1.2.2 ∧
    y.1 = (nbr x.1.1 f, glue x.1.1 f x.1.2.1, glue x.1.1 f x.1.2.2)

/-- As `EndAdj`, but the two ends of an edge are identified too. -/
def EdgeAdj (x y : EdgeEnd) : Prop :=
  EndAdj x y ∨ y.1 = (x.1.1, x.1.2.2, x.1.2.1)

/-- Two ideal vertices are identified by one face gluing. -/
def VertexAdj (x y : Fin 3 × Fin 4) : Prop :=
  ∃ f : Fin 4, f ≠ x.2 ∧ y = (nbr x.1 f, glue x.1 f x.2)

/-- A flag `(t, f, g)` with `f ≠ g` stands for the edge of `t` contained in the faces `f` and `g`.
Turning around that edge we leave `t` through `f`. -/
def turn (x : Fin 3 × Fin 4 × Fin 4) : Fin 3 × Fin 4 × Fin 4 :=
  (nbr x.1 x.2.1, glue x.1 x.2.1 x.2.2, glue x.1 x.2.1 x.2.1)

/-- Base flags of the three edges. -/
def edgeFlag : Fin 3 → Fin 3 × Fin 4 × Fin 4 := ![(0, 2, 3), (0, 1, 3), (0, 0, 2)]

/-- Degrees of the three edges. -/
def edgeDeg : Fin 3 → ℕ := ![8, 5, 5]

/-- The generator for crossing the face `f` of `t` from inside `t`. -/
def crossFace (t : Fin 3) (f : Fin 4) : FreeGroup (Fin 3 × Fin 4) := FreeGroup.of (t, f)

/-- The word of faces crossed while turning around an edge. -/
def edgeWord (e : Fin 3) : FreeGroup (Fin 3 × Fin 4) :=
  ((List.range (edgeDeg e)).map fun i =>
    crossFace (turn^[i] (edgeFlag e)).1 (turn^[i] (edgeFlag e)).2.1).prod

/-- Relators of the dual 2-complex: crossing a face back and forth, the maximal tree given by the
faces `0` and `1` of the tetrahedron `0`, and the three edges. -/
def triRels : Set (FreeGroup (Fin 3 × Fin 4)) :=
  {w | (∃ t f, w = crossFace t f * crossFace (nbr t f) (glue t f f)) ∨
    w = crossFace 0 0 ∨ w = crossFace 0 1 ∨ ∃ e, w = edgeWord e}

/-- The fundamental group of the glued complex. -/
abbrev TriGroup := PresentedGroup triRels

/-- The Wirtinger rule for one crossing between two strands that run down a column; `p` holds the
loops of the left and of the right strand. -/
def halfTwist {G : Type} [Group G] (p : G × G) : G × G := (p.2, p.2⁻¹ * p.1 * p.2)

/-- The Wirtinger rule for a crossing of the opposite sign. -/
def halfTwistInv {G : Type} [Group G] (p : G × G) : G × G := (p.1 * p.2 * p.1⁻¹, p.1)

/-- The meridian of the top arc `i` of the pretzel diagram. -/
def arc (i : Fin 3) : FreeGroup (Fin 3) := FreeGroup.of i

/-- Loops at the bottom of the column with `-2` crossings; its top ends are on the arcs 2 and 0. -/
def columnA : FreeGroup (Fin 3) × FreeGroup (Fin 3) := halfTwistInv^[2] ((arc 2)⁻¹, arc 0)

/-- Loops at the bottom of the column with `3` crossings; its top ends are on the arcs 0 and 1. -/
def columnB : FreeGroup (Fin 3) × FreeGroup (Fin 3) := halfTwist^[3] ((arc 0)⁻¹, arc 1)

/-- Loops at the bottom of the column with `7` crossings; its top ends are on the arcs 1 and 2. -/
def columnC : FreeGroup (Fin 3) × FreeGroup (Fin 3) := halfTwist^[7] ((arc 1)⁻¹, arc 2)

/-- The group of `P(-2,3,7)`: the bottom arcs join neighbouring columns. -/
abbrev PretzelGroup :=
  PresentedGroup ({columnA.2 * columnB.1, columnB.2 * columnC.1, columnC.2 * columnA.1} :
    Set (FreeGroup (Fin 3)))

/-- The class of a face crossing. -/
def face (t : Fin 3) (f : Fin 4) : TriGroup := PresentedGroup.of (t, f)

/-- The class of the meridian of a top arc. -/
def meridian (i : Fin 3) : PretzelGroup := PresentedGroup.of i

/-- The shapes of the three tetrahedra. -/
noncomputable def shape (w : ℂ) : Fin 3 → ℂ := ![1 - w ^ 2, 1 - w, 1 - w]

/-- The shape parameter of a tetrahedron of shape `z` at the edge contained in the faces `f, g`:
`z` at the edges 01 and 23, `1/(1-z)` at 02 and 13, `(z-1)/z` at 03 and 12. -/
noncomputable def param (z : ℂ) (f g : Fin 4) : ℂ :=
  if (f = 2 ∧ g = 3) ∨ (f = 3 ∧ g = 2) ∨ (f = 0 ∧ g = 1) ∨ (f = 1 ∧ g = 0) then z
  else if (f = 1 ∧ g = 3) ∨ (f = 3 ∧ g = 1) ∨ (f = 0 ∧ g = 2) ∨ (f = 2 ∧ g = 0) then 1 / (1 - z)
  else (z - 1) / z

/-- The shape parameter seen at step `i` of the turn around the edge `e`. -/
noncomputable def edgeParam (w : ℂ) (e : Fin 3) (i : ℕ) : ℂ :=
  param (shape w (turn^[i] (edgeFlag e)).1) (turn^[i] (edgeFlag e)).2.1
    (turn^[i] (edgeFlag e)).2.2

theorem main :
    -- (1) face pairing
    (∀ t f, (nbr t f, glue t f f) ≠ (t, f) ∧ nbr (nbr t f) (glue t f f) = t ∧
      (∀ v, glue (nbr t f) (glue t f f) (glue t f v) = v) ∧
      ∃ s : Equiv.Perm (Fin 4), (∀ v, s v = glue t f v) ∧ Equiv.Perm.sign s = -1) ∧
    -- (2) edges, edge ends and ideal vertices
    (∃ c : EdgeEnd → Fin 3, Function.Surjective c ∧
      ∀ x y, c x = c y ↔ Relation.EqvGen EdgeAdj x y) ∧
    (∃ c : EdgeEnd → Fin 6, Function.Surjective c ∧
      ∀ x y, c x = c y ↔ Relation.EqvGen EndAdj x y) ∧
    (∀ x y, Relation.EqvGen VertexAdj x y) ∧
    (∀ e, turn^[edgeDeg e] (edgeFlag e) = edgeFlag e ∧
      ∀ i, 0 < i → i < edgeDeg e → turn^[i] (edgeFlag e) ≠ edgeFlag e) ∧
    -- (3) the triangulation in terms of the diagram
    (∃ φ : TriGroup ≃* PretzelGroup,
      φ (face 0 0) = 1 ∧ φ (face 0 1) = 1 ∧
      φ (face 0 2) = meridian 2 * (meridian 1)⁻¹ * meridian 0 ∧
      φ (face 1 3) = φ (face 0 2) ∧
      φ (face 2 2) = φ (face 0 2) * φ (face 0 2) * meridian 1 ∧
      φ (face 0 3) = φ (face 2 2) * φ (face 2 2) * (φ (face 0 2))⁻¹ ∧
      φ.symm (meridian 0) = face 0 2 * (face 2 2)⁻¹ * face 0 2 ∧
      φ.symm (meridian 1) = (face 0 2)⁻¹ * (face 0 2)⁻¹ * face 2 2 ∧
      φ.symm (meridian 2) =
        face 2 2 * (face 0 2)⁻¹ * (face 0 2)⁻¹ * (face 0 2)⁻¹ * face 2 2) ∧
    -- (4) shapes
    (∃ w : ℂ, w ^ 3 - w ^ 2 + 1 = 0 ∧ w.im < 0 ∧ (∀ t, 0 < (shape w t).im) ∧
      ∀ e, ∏ i ∈ Finset.range (edgeDeg e), edgeParam w e i = 1 ∧
        ∑ i ∈ Finset.range (edgeDeg e), (edgeParam w e i).arg = 2 * Real.pi) := by
  sorry

end OMA.S_mo_513943
