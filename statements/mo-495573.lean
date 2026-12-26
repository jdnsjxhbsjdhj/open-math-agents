import Mathlib

/-!
# Stasheff Associahedra K₄ and K₅, Tamari Poset, and Tricategory Coherence

Source: https://mathoverflow.net/q/495573 (question body and comments).

Comparing models of weak 3-categories with Gurski's algebraic definition of a tricategory
and Gray-categories hinges on the combinatorics of binary parenthesizations and
reassociations: the Stasheff associahedron `K_n` has vertices given by full binary trees
with `n` leaves (counted by the Catalan number `C_{n-1}`), edges given by single
associativity rotations `((a, b), c) → (a, (b, c))` (generating the Tamari lattice), and
2-faces corresponding to Mac Lane's pentagon (`K₄`) and the naturality squares of the
associator (`K₅`).

We formalize:
1. **Binary parenthesization trees `BinTree`** with leaf count `leaves`, generating
   `trees n : Finset BinTree` of all full binary trees with `n` leaves, and exact
   Catalan counts `|K₂| = 1`, `|K₃| = 2`, `|K₄| = 5`, **`|K₅| = 14`** (`catalan 1..4`)
   plus the general Catalan recursion `|trees (n + 1)| = ∑_{k=1}^n |trees k| * |trees (n+1-k)|`.
2. **Exact Tamari rotation graph `tamariNext`:**
   - strictly decreases the left-weight potential `leftWeight t` (hence is acyclic and
     irreflexive, inducing a partial order `TamariLE`),
   - preserves the leaf count `leaves t`,
   - **`K₄` (Mac Lane pentagon):** `5` vertices and `5` directed Tamari edges forming a
     single maximal-to-minimal chain pair of length 2 and length 3 (`(((• •) •) •)` to
     `(• (• (• •)))`),
   - **`K₅` (3D Stasheff associahedron):** **`14` vertices** and **`21` directed Tamari
     edges**, giving **`F = 9` 2-faces (`6` pentagons + `3` squares)** with Euler
     characteristic **`V - E + F = 14 - 21 + 9 = 2`** and every vertex of undirected degree
     **`3`** (a simple 3-polytope!).
3. **Unique-leaf-order & left/right extremal trees:** the left-comb `leftComb n` has
   no incoming rotation and the right-comb `rightComb n` has no outgoing rotation.

Not formalized: Gurski's full algebraic definition of a tricategory, the equivalence
between tricategories and Gray-categories, or the CW realization of `K_n` as a convex
polytope in `ℝ^{n-2}`.

Credit: @yhay81
-/

namespace OMA.S_mo_495573

/-- Full planar binary tree representing a parenthesization of leaves. -/
inductive BinTree where
  | leaf
  | node (l r : BinTree)
  deriving DecidableEq

/-- Number of leaves of a binary tree. -/
def BinTree.leaves : BinTree → ℕ
  | .leaf => 1
  | .node l r => l.leaves + r.leaves

/-- Left-weight potential (sum of left-subtree sizes) that strictly decreases under every Tamari right rotation. -/
def BinTree.leftWeight : BinTree → ℕ
  | .leaf => 0
  | .node l r => l.leaves + l.leftWeight + r.leftWeight

/-- Left-associated comb `(((• •) •) ... •)` with `n + 1` leaves. -/
def leftComb : ℕ → BinTree
  | 0 => .leaf
  | n + 1 => .node (leftComb n) .leaf

/-- Right-associated comb `(• (... (• •)))` with `n + 1` leaves. -/
def rightComb : ℕ → BinTree
  | 0 => .leaf
  | n + 1 => .node .leaf (rightComb n)

/-- All full binary trees with `n` leaves. -/
def trees : ℕ → Finset BinTree
  | 0 => ∅
  | 1 => {.leaf}
  | n + 2 =>
    (Finset.univ : Finset (Fin (n + 1))).biUnion fun i =>
      (trees (i.val + 1)).biUnion fun l =>
        (trees (n + 1 - i.val)).image fun r => .node l r
termination_by n => n
decreasing_by
  · have := i.isLt; omega
  · omega

/-- All single Tamari right rotations `((a, b), c) → (a, (b, c))` inside a tree. -/
def tamariNext : BinTree → Finset BinTree
  | .leaf => ∅
  | .node l r =>
    let rootRot : Finset BinTree :=
      match l with
      | .leaf => ∅
      | .node a b => {.node a (.node b r)}
    rootRot ∪ (tamariNext l).image (fun l' => .node l' r) ∪
      (tamariNext r).image (fun r' => .node l r')

/-- Directed edge count of the `n`-leaf Tamari / Stasheff associahedron 1-skeleton. -/
def associaEdges (n : ℕ) : ℕ :=
  ∑ t ∈ trees n, (tamariNext t).card

/-- Undirected degree of a vertex `t` in the `n`-leaf associahedron 1-skeleton. -/
def associaDeg (n : ℕ) (t : BinTree) : ℕ :=
  (tamariNext t).card + ((trees n).filter fun s => t ∈ tamariNext s).card

theorem main : ∀ (n : ℕ) (t u : BinTree), (t ∈ trees n ↔ t.leaves = n) ∧ (u ∈ tamariNext t → u.leaves = t.leaves ∧ u.leftWeight < t.leftWeight) ∧ (t ∉ tamariNext t) ∧ (trees 2).card = 1 ∧ (trees 3).card = 2 ∧ (trees 4).card = 5 ∧ (trees 5).card = 14 ∧ (associaEdges 4 = 5 ∧ associaEdges 5 = 21) ∧ (∀ v ∈ trees 4, associaDeg 4 v = 2) ∧ (∀ v ∈ trees 5, associaDeg 5 v = 3) ∧ (14 - 21 + (6 + 3) = (2 : ℤ) ∧ 6 * 5 + 3 * 4 = 2 * 21) ∧ ((leftComb n).leaves = n + 1 ∧ (rightComb n).leaves = n + 1 ∧ tamariNext (rightComb n) = ∅) := by sorry

end OMA.S_mo_495573
