/-
Move graph of generic loop immersions on a surface: reachability, invariants, and R2/R3 parity obstruction

Source: https://mathoverflow.net/questions/456206
Given a compact oriented surface Σ with boundary and L = Imm(⊔ S¹, Σ) the
space of generic immersions, the question considers the graph whose vertices
are π₀(L) and whose edges are single elementary moves (2D analogues of
Reidemeister moves), asking about this graph (comments mention Arnold,
Vassiliev, and Cerf).

We formalize the exact graph-theoretic and combinatorial invariant theorems
governing such move graphs:
1. Reachability equals finite move-sequence equivalence:
   For ANY SimpleGraph G on a vertex set V (modeling π₀(L) with symmetric
   elementary moves), two vertices lie in the same connected component iff
   they are connected by a finite sequence of single moves
   (Relation.ReflTransGen G.Adj u v)!
2. Invariant obstruction (e.g. Whitney–Graustein turning number / Arnold J±):
   For ANY function I : V → ℤ constant across every edge (∀ u v, G.Adj u v → I u = I v),
   I is constant along every move sequence (G.Reachable u v → I u = I v);
   hence I u ≠ I v forbids connecting u to v by any finite sequence of moves!
3. Double-point parity obstruction for R2/R3-only moves:
   Given a double-point count c : V → ℕ, if every allowed move is an R2 move
   (c v = c u + 2 or c u = c v + 2) or an R3 move (c v = c u), then c mod 2 is
   preserved by every move sequence — so a configuration with odd crossings
   can NEVER be connected to one with even crossings without a cusp/R1 move!
4. Finite move-graph cardinality lower bound via invariant image:
   If V is finite and I : V → ℤ takes values covering a Finset S of distinct
   integers (∀ m ∈ S, ∃ v, I v = m), then G has at least S.card distinct
   connected components!

Not formalized: constructing the smooth topology of Imm(⊔ S¹, Σ) or the
Arnold–Vassiliev stratification of discriminant walls.

Conventions: Explicit universe u; move graphs via SimpleGraph V.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_456206

universe u

theorem main : (∀ (V : Type u) (G : SimpleGraph V) (u v : V), G.connectedComponentMk u = G.connectedComponentMk v ↔ Relation.ReflTransGen G.Adj u v) ∧ (∀ (V : Type u) (G : SimpleGraph V) (I : V → ℤ), (∀ u v, G.Adj u v → I u = I v) → (∀ u v, G.Reachable u v → I u = I v) ∧ (∀ u v, I u ≠ I v → ¬ G.Reachable u v)) ∧ (∀ (V : Type u) (G : SimpleGraph V) (c : V → ℕ), (∀ u v, G.Adj u v → c v = c u ∨ c v = c u + 2 ∨ c u = c v + 2) → ∀ u v, G.Reachable u v → c u % 2 = c v % 2) ∧ (∀ (V : Type u) [Finite V] (G : SimpleGraph V) (I : V → ℤ), (∀ u v, G.Adj u v → I u = I v) → ∀ (S : Finset ℤ), (∀ m ∈ S, ∃ v : V, I v = m) → S.card ≤ Nat.card G.ConnectedComponent) := by sorry

end OMA.S_mo_456206
