import Mathlib

namespace OMA.S_b2_tcs_7035

/-- Finite directed graph on `Fin n` represented by a Boolean adjacency matrix. -/
structure Digraph (n : ℕ) where
  adj : Fin n → Fin n → Bool

/-- Directed edge relation induced on the complement of vertex set `S`. -/
def inducedRel {n : ℕ} (G : Digraph n) (S : Finset (Fin n)) (u v : Fin n) : Prop :=
  u ∉ S ∧ v ∉ S ∧ G.adj u v = true

/-- `S` is a Directed Feedback Vertex Set (DFVS) of `G` iff deleting `S` leaves no directed cycle. -/
def IsDFVS {n : ℕ} (G : Digraph n) (S : Finset (Fin n)) : Prop :=
  ∀ v : Fin n, ¬ Relation.TransGen (inducedRel G S) v v

/-- `G` is a tournament (loopless, antisymmetric, complete orientation of all distinct pairs). -/
def IsTournament {n : ℕ} (G : Digraph n) : Prop :=
  (∀ u : Fin n, G.adj u u = false) ∧
  (∀ u v : Fin n, u ≠ v → (G.adj u v = true ↔ G.adj v u = false))

/-- Deterministic search for a directed 3-cycle in `G - S` (checks all triples in `Fin n`). -/
def findTriangle {n : ℕ} (G : Digraph n) (S : Finset (Fin n)) :
    Option (Fin n × Fin n × Fin n) :=
  ((List.finRange n).product ((List.finRange n).product (List.finRange n))).find?
    (fun t =>
      let a := t.1
      let b := t.2.1
      let c := t.2.2
      decide (a ∉ S) && decide (b ∉ S) && decide (c ∉ S) &&
      G.adj a b && G.adj b c && G.adj c a)

/-- Exact deterministic single-exponential `O(3^k · n^3)` FPT branching algorithm for
Tournament Directed Feedback Vertex Set, returning `(decidesYes, recursiveCalls)`. -/
def solveTournamentDFVS {n : ℕ} (G : Digraph n) : ℕ → Finset (Fin n) → Bool × ℕ
  | k, S =>
    match findTriangle G S with
    | none => (true, 1)
    | some (a, b, c) =>
      match k with
      | 0 => (false, 1)
      | k' + 1 =>
        let r1 := solveTournamentDFVS G k' (insert a S)
        let r2 := solveTournamentDFVS G k' (insert b S)
        let r3 := solveTournamentDFVS G k' (insert c S)
        (r1.1 || r2.1 || r3.1, 1 + r1.2 + r2.2 + r3.2)

/-- Core theorems for Directed Feedback Vertex Set (`b2-tcs-7035`):
1. **Exact Single-Exponential `3^(k+1)` Deterministic FPT Algorithm for Tournament DFVS**:
   For every `n`-vertex tournament `G` and deletion budget `k : ℕ`, `solveTournamentDFVS G k ∅`
   decides `∃ T : Finset (Fin n), T.card ≤ k ∧ IsDFVS G T` with 100% exactness and makes at most
   `2 * calls + 1 ≤ 3 ^ (k + 1)` recursive branching calls (single-exponential in `k`, with
   `k`-independent polynomial work `O(n^3)` per node).
2. **DAG ↔ Topological Ordering Equivalence for General Digraphs**:
   For every digraph `G` and vertex subset `S`, `IsDFVS G S` holds iff `G - S` admits a strict
   topological numbering `ord : Fin n → ℕ`.
3. **General-Digraph DFVS Reduction Rules & Packing Lower Bound**:
   - Forced self-loop rule: `G.adj v v = true → v ∈ S` for every DFVS `S`.
   - Source/sink safe irrelevance rule: a vertex with in-degree 0 or out-degree 0 satisfies
     `IsDFVS G S ↔ IsDFVS G (S.erase v)`.
   - Vertex-disjoint cycle packing lower bound: `m` pairwise vertex-disjoint directed cycles
     force `m ≤ S.card` for every DFVS `S`. -/
theorem main :
    (∀ {n : ℕ} (G : Digraph n) (k : ℕ), IsTournament G →
      ((solveTournamentDFVS G k ∅).1 = true ↔
        ∃ T : Finset (Fin n), T.card ≤ k ∧ IsDFVS G T) ∧
      2 * (solveTournamentDFVS G k ∅).2 + 1 ≤ 3 ^ (k + 1)) ∧
    (∀ {n : ℕ} (G : Digraph n) (S : Finset (Fin n)),
      IsDFVS G S ↔
        ∃ ord : Fin n → ℕ, ∀ u v : Fin n, u ∉ S → v ∉ S → G.adj u v = true → ord u < ord v) ∧
    (∀ {n : ℕ} (G : Digraph n) (S : Finset (Fin n)) (v : Fin n),
      (G.adj v v = true → IsDFVS G S → v ∈ S) ∧
      (((∀ u : Fin n, G.adj u v = false) ∨ (∀ w : Fin n, G.adj v w = false)) →
        (IsDFVS G S ↔ IsDFVS G (S.erase v)))) ∧
    (∀ {n m : ℕ} (G : Digraph n) (F : Fin m → Finset (Fin n)),
      (∀ i j : Fin m, i ≠ j → Disjoint (F i) (F j)) →
      (∀ i : Fin m, ∃ v ∈ F i,
        Relation.TransGen (fun a b => a ∈ F i ∧ b ∈ F i ∧ G.adj a b = true) v v) →
      ∀ S : Finset (Fin n), IsDFVS G S → m ≤ S.card) := by
  sorry

end OMA.S_b2_tcs_7035
