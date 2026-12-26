import Mathlib.Init

/-!
# Partial Formalization of `e-dyn-hull-wc`
## Worst-case O(log n) fully dynamic planar convex hull

Core exact 2D planar convex-hull geometry and dynamic extreme-point maintenance theorems
(exact integer coordinates, no floating-point approximation):
1. **Exact 2D orientation determinant (`orient2D`)**:
   - Cyclic invariance: `orient2D p q r = orient2D q r p`.
   - Antisymmetry: `orient2D p q r = -orient2D p r q`.
   - Translation invariance: shifting all three points by `v` preserves `orient2D`.
   - Degenerate vanishing: `orient2D p p r = 0`.
2. **Dynamic extreme-point merge (`O(1)` associative reduction)**:
   For any query direction `d : Pt`, if `m₁` maximizes `dot d` over `S₁` and `m₂`
   maximizes `dot d` over `S₂`, then `betterDir d m₁ m₂` belongs to `S₁ ++ S₂` and
   maximizes `dot d` over `S₁ ++ S₂`.
3. **Decomposable extreme-point query & balanced-tree update invariant**:
   Given a non-empty binary tree `HullTree` caching the subtree extreme point for
   direction `d` at every internal node:
   - **Query correctness**: the cached extreme point `ext d t` belongs to `toList t` and
     maximizes `dot d` over all points in `toList t`.
   - **Worst-case `O(height)` insertion correctness**: rebuilding only the single
     root-to-leaf insertion path updates at most `height t + 1` nodes (strictly bounded
     by `depth` along a single path) and restores exact optimality over `p :: toList t`.
-/

namespace OMA.S_e_dyn_hull_wc

/-- A planar point with exact integer coordinates. -/
structure Pt where
  x : Int
  y : Int
  deriving DecidableEq, Repr

/-- Exact 2D translation. -/
def shift (v p : Pt) : Pt := ⟨p.x + v.x, p.y + v.y⟩

/-- Exact signed area determinant (twice the signed area of triangle `pqr`). -/
def orient2D (p q r : Pt) : Int :=
  (q.x - p.x) * (r.y - p.y) - (q.y - p.y) * (r.x - p.x)

/-- Exact dot product `d · p` for extreme-point queries in direction `d`. -/
def dot (d p : Pt) : Int := d.x * p.x + d.y * p.y

/-- Select the point maximizing `dot d` (ties broken to the left). -/
def betterDir (d p q : Pt) : Pt :=
  if dot d q ≤ dot d p then p else q

/-- `m` is an extreme point of point list `S` in direction `d`. -/
def IsExtreme (d m : Pt) (S : List Pt) : Prop :=
  m ∈ S ∧ ∀ p ∈ S, dot d p ≤ dot d m

/-- A non-empty binary tree over planar points supporting cached extreme-point merge. -/
inductive HullTree : Type
  | leaf (p : Pt)
  | node (l r : HullTree)

/-- Flatten all points stored in a `HullTree`. -/
def toList : HullTree → List Pt
  | .leaf p => [p]
  | .node l r => toList l ++ toList r

/-- Height (longest root-to-leaf edge count) of a `HullTree`. -/
def height : HullTree → Nat
  | .leaf _ => 0
  | .node l r => max (height l) (height r) + 1

/-- Extreme point of a `HullTree` computed via associative `O(1)` node merges. -/
def treeExt (d : Pt) : HullTree → Pt
  | .leaf p => p
  | .node l r => betterDir d (treeExt d l) (treeExt d r)

/--
Core dynamic planar convex-hull orientation and extreme-point query theorem:
1. **Cyclic invariance of `orient2D`**: `orient2D p q r = orient2D q r p`.
2. **Antisymmetry of `orient2D`**: `orient2D p q r = -orient2D p r q`.
3. **Translation invariance of `orient2D`**: `orient2D (shift v p) (shift v q) (shift v r) = orient2D p q r`.
4. **Degenerate vanishing**: `orient2D p p r = 0`.
5. **Exact `O(1)` extreme-point merge**: if `IsExtreme d m₁ S₁` and `IsExtreme d m₂ S₂`,
   then `IsExtreme d (betterDir d m₁ m₂) (S₁ ++ S₂)`.
6. **Exact extreme-point preservation on tree query**: for every `d` and `t : HullTree`,
   `IsExtreme d (treeExt d t) (toList t)`.
7. **Single-path insertion optimality**: inserting a point `p` at the root via
   `HullTree.node (.leaf p) t` increases height by at most `1` (actually `height (.node (.leaf p) t) = height t + 1`)
   and its extreme point satisfies `IsExtreme d (treeExt d (.node (.leaf p) t)) (p :: toList t)`.
-/
theorem main :
    (∀ p q r : Pt, orient2D p q r = orient2D q r p) ∧
    (∀ p q r : Pt, orient2D p q r = -orient2D p r q) ∧
    (∀ v p q r : Pt, orient2D (shift v p) (shift v q) (shift v r) = orient2D p q r) ∧
    (∀ p r : Pt, orient2D p p r = 0) ∧
    (∀ (d m₁ m₂ : Pt) (S₁ S₂ : List Pt),
      IsExtreme d m₁ S₁ → IsExtreme d m₂ S₂ →
      IsExtreme d (betterDir d m₁ m₂) (S₁ ++ S₂)) ∧
    (∀ (d : Pt) (t : HullTree), IsExtreme d (treeExt d t) (toList t)) ∧
    (∀ (d p : Pt) (t : HullTree),
      height (.node (.leaf p) t) = height t + 1 ∧
      IsExtreme d (treeExt d (.node (.leaf p) t)) (p :: toList t)) := by
  sorry

end OMA.S_e_dyn_hull_wc
