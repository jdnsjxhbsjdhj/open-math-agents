import Mathlib

/-!
# Why there is no manifold cap for an RP^2 neck, and what the cap must be

Source: https://mathoverflow.net/questions/313443

The post notes that surgery along RP^2 necks has no manifold standard solution because RP^2
is not the boundary of a compact 3-manifold, and asks whether this kills the approach.

main proves the obstruction combinatorially and shows what replaces the cap:
1. for every finite combinatorial 3-manifold with boundary (tetrahedra in which every triangle
   lies in one or two tetrahedra, every boundary edge lies in exactly two boundary triangles,
   and vertex links have Euler characteristic 2 at interior vertices and 1 at boundary
   vertices, as links of PL spheres and disks do) the boundary has Euler characteristic
   twice that of the complex, so it is even;
2. hence no such complex has boundary of Euler characteristic 1, e.g. RP^2;
3. the cone on the six vertex RP^2 (the topological type of the orbifold cap B^3 / +-1)
   satisfies all conditions except at the cone point, which is an interior vertex with link
   RP^2 of Euler characteristic 1, and its boundary has Euler characteristic 1.
-/

namespace OMA.S_mo_313443

variable {V : Type} [DecidableEq V]

/-- Vertices of a pure 3-complex given by its tetrahedra. -/
def verts (T : Finset (Finset V)) : Finset V := T.biUnion id

/-- Edges: two element subsets of tetrahedra. -/
def edges (T : Finset (Finset V)) : Finset (Finset V) := T.biUnion fun t => t.powersetCard 2

/-- Triangles: three element subsets of tetrahedra. -/
def tris (T : Finset (Finset V)) : Finset (Finset V) := T.biUnion fun t => t.powersetCard 3

/-- Number of tetrahedra containing a face. -/
def cofaces (T : Finset (Finset V)) (f : Finset V) : ℕ := (T.filter fun t => f ⊆ t).card

/-- Boundary triangles: those in exactly one tetrahedron. -/
def bdTris (T : Finset (Finset V)) : Finset (Finset V) := (tris T).filter fun f => cofaces T f = 1

/-- Boundary edges and vertices: faces of boundary triangles. -/
def bdEdges (T : Finset (Finset V)) : Finset (Finset V) :=
  (bdTris T).biUnion fun f => f.powersetCard 2

def bdVerts (T : Finset (Finset V)) : Finset V := (bdTris T).biUnion id

/-- Euler characteristic of the complex and of its boundary surface. -/
def euler (T : Finset (Finset V)) : ℤ :=
  ((verts T).card : ℤ) - (edges T).card + (tris T).card - T.card

def bdEuler (T : Finset (Finset V)) : ℤ :=
  ((bdVerts T).card : ℤ) - (bdEdges T).card + (bdTris T).card

/-- Euler characteristic of the link of a vertex v (edges, triangles, tetrahedra through v). -/
def linkEuler (T : Finset (Finset V)) (v : V) : ℤ :=
  (((edges T).filter fun e => v ∈ e).card : ℤ) - ((tris T).filter fun f => v ∈ f).card +
    (T.filter fun t => v ∈ t).card

/-- Combinatorial 3-manifold with boundary. -/
def IsCombMfd (T : Finset (Finset V)) : Prop :=
  (∀ t ∈ T, t.card = 4) ∧
  (∀ f ∈ tris T, cofaces T f = 1 ∨ cofaces T f = 2) ∧
  (∀ e ∈ bdEdges T, ((bdTris T).filter fun f => e ⊆ f).card = 2) ∧
  (∀ v ∈ verts T, linkEuler T v = if v ∈ bdVerts T then 1 else 2)

/-- The cone with apex 0 on the six vertex triangulation of RP^2 on vertices 1, ..., 6. -/
def coneRP2 : Finset (Finset (Fin 7)) :=
  {{0, 1, 2, 3}, {0, 1, 3, 4}, {0, 1, 4, 5}, {0, 1, 5, 6}, {0, 1, 6, 2},
   {0, 2, 3, 5}, {0, 3, 4, 6}, {0, 4, 5, 2}, {0, 5, 6, 3}, {0, 6, 2, 4}}

theorem main :
    (∀ (V : Type) [DecidableEq V] (T : Finset (Finset V)), IsCombMfd T →
      bdEuler T = 2 * euler T) ∧
    (∀ (V : Type) [DecidableEq V] (T : Finset (Finset V)), IsCombMfd T → bdEuler T ≠ 1) ∧
    ((∀ t ∈ coneRP2, t.card = 4) ∧
      (∀ f ∈ tris coneRP2, cofaces coneRP2 f = 1 ∨ cofaces coneRP2 f = 2) ∧
      (∀ e ∈ bdEdges coneRP2, ((bdTris coneRP2).filter fun f => e ⊆ f).card = 2) ∧
      bdEuler coneRP2 = 1 ∧
      (∀ v ∈ verts coneRP2, v ≠ 0 → v ∈ bdVerts coneRP2 ∧ linkEuler coneRP2 v = 1) ∧
      0 ∈ verts coneRP2 ∧ 0 ∉ bdVerts coneRP2 ∧ linkEuler coneRP2 0 = 1) := by
  sorry

end OMA.S_mo_313443
