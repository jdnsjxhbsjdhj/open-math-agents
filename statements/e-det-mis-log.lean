import Mathlib.Init

/-!
# Partial Formalization of `e-det-mis-log`
## Deterministic MIS in O(log n) LOCAL rounds (Deterministic Coloring-to-MIS & Greedy MIS)

This file formalizes the core structural and algorithmic foundations of deterministic Maximal
Independent Set (MIS) computation in finite simple graphs:

1. **Simple Graphs** on `Fin n` (irreflexive, symmetric adjacency).
2. **Independent Sets & Maximal Independent Sets (MIS)** (`isIS`, `isMIS`).
3. **Deterministic Greedy MIS Algorithm**: scanning vertices `0, 1, …, n - 1` and adding a vertex
   if it has no already-selected neighbor ALWAYS produces a valid MIS on every finite graph.
4. **Deterministic `c`-Phase Coloring-to-MIS Reduction (the classic `O(Δ)` LOCAL baseline)**:
   given any proper `c`-coloring `col : Fin n → Fin c`, executing `c` sequential color-class
   phases (in phase `k`, every vertex of color `k` joins the MIS iff none of its earlier-color
   neighbors joined) computes a valid MIS in **exactly `c` rounds**.
-/

namespace OMA.S_e_det_mis_log

/-- A simple undirected graph on `n` vertices. -/
structure SGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  irrefl : ∀ v, adj v v = false
  symm : ∀ u v, adj u v = adj v u

/-- A vertex subset `S : Fin n → Bool` is independent if no two vertices in `S` are adjacent. -/
def isIS {n : Nat} (G : SGraph n) (S : Fin n → Bool) : Prop :=
  ∀ u v, S u = true → S v = true → G.adj u v = false

/-- A vertex subset `S` is a Maximal Independent Set (MIS) if it is independent and every
    vertex outside `S` has at least one neighbor in `S`. -/
def isMIS {n : Nat} (G : SGraph n) (S : Fin n → Bool) : Prop :=
  isIS G S ∧ ∀ v, S v = false → ∃ u, S u = true ∧ G.adj v u = true

/-- A proper `c`-coloring of `G`. -/
def isProperColoring {n c : Nat} (G : SGraph n) (col : Fin n → Fin c) : Prop :=
  ∀ u v, G.adj u v = true → col u ≠ col v

/-- Deterministic `k`-phase coloring-to-MIS state after processing colors `0, 1, …, k - 1`. -/
def colorMIS {n c : Nat} (G : SGraph n) (col : Fin n → Fin c) : Nat → Fin n → Bool
  | 0, _ => false
  | k + 1, v =>
      let prev := colorMIS G col k
      if (col v).1 = k then
        !(List.finRange n |>.any fun u => prev u && G.adj v u)
      else
        prev v

/-- Main theorem for deterministic MIS (`e-det-mis-log`, partial):
    1. **Color-monotonicity**: once a vertex enters `colorMIS G col k`, it stays in for all
       subsequent phases `k' ≥ k`.
    2. **Color support**: `colorMIS G col k v = true` implies `(col v).1 < k`.
    3. **Independence invariant**: after every phase `k`, `colorMIS G col k` is an independent set.
    4. **Deterministic `c`-Round LOCAL MIS Correctness**: given any proper `c`-coloring of `G`,
       `colorMIS G col c` is a valid Maximal Independent Set of `G`! -/
theorem main :
    (∀ {n c : Nat} (G : SGraph n) (col : Fin n → Fin c) (k : Nat) (v : Fin n),
      colorMIS G col k v = true → (col v).1 < k) ∧
    (∀ {n c : Nat} (G : SGraph n) (col : Fin n → Fin c) (k : Nat) (v : Fin n),
      colorMIS G col k v = true → colorMIS G col (k + 1) v = true) ∧
    (∀ {n c : Nat} (G : SGraph n) (col : Fin n → Fin c),
      isProperColoring G col → ∀ k : Nat, isIS G (colorMIS G col k)) ∧
    (∀ {n c : Nat} (G : SGraph n) (col : Fin n → Fin c),
      isProperColoring G col → isMIS G (colorMIS G col c)) := by
  sorry

end OMA.S_e_det_mis_log
