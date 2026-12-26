import Mathlib

namespace OMA.S_e_emst_3d

/-- Euclidean distance between the endpoints of an unordered vertex pair `e : Sym2 (Fin n)`. -/
noncomputable def edgeDist {d n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin d))
    (e : Sym2 (Fin n)) : ℝ :=
  Sym2.lift ⟨fun u v => dist (P u) (P v), fun u v => dist_comm (P u) (P v)⟩ e

/-- Total Euclidean weight of a simple graph `G` on `Fin n` with vertex positions `P`. -/
noncomputable def totalWeight {d n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin d))
    (G : SimpleGraph (Fin n)) : ℝ := by
  classical
  exact ∑ e ∈ G.edgeFinset, edgeDist P e

/-- `T` is an exact Euclidean Minimum Spanning Tree (EMST) of `P : Fin n → ℝ^d`:
it is a spanning tree on `Fin n` minimizing total Euclidean edge weight among all spanning trees. -/
def IsEMST {d n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin d)) (T : SimpleGraph (Fin n)) : Prop :=
  T.IsTree ∧ ∀ T' : SimpleGraph (Fin n), T'.IsTree → totalWeight P T ≤ totalWeight P T'

/-- Degree of vertex `u` in a simple graph `G` on `Fin n`. -/
noncomputable def vertexDeg {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v => G.Adj u v)).card

/-- The consecutive path graph `0 - 1 - ... - (n - 1)` on `Fin n`. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.1 + 1 = v.1 ∨ v.1 + 1 = u.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by omega⟩

/-- Core structural and algorithmic theorems for Exact Euclidean Minimum Spanning Trees (EMST)
in arbitrary Euclidean dimension `d` (in particular all `d ≥ 3`):
1. **Fundamental Cut-Optimality Property**: Removing any edge `{u, v}` of an EMST `T` splits `T`
   into two components; `{u, v}` has minimum Euclidean length among all pairs crossing the cut.
2. **EMST ⊆ RNG ⊆ Gabriel Graph**: Every edge `{u, v}` of an EMST satisfies the empty-lune
   inequality `dist (P u) (P v) ≤ max (dist (P u) (P w)) (dist (P v) (P w))` and the Gabriel
   empty-diametral-ball inequality `dist (P u) (P v) ^ 2 ≤ dist (P u) (P w) ^ 2 + dist (P v) (P w) ^ 2`.
3. **Unique Nearest-Neighbor Membership**: If `v ≠ u` is the strict nearest neighbor of `u`,
   then `{u, v}` belongs to every EMST of `P`.
4. **60-Degree Angle Separation & Universal Kissing-Number Degree Bound `deg_T(u) ≤ 3^d`**:
   Any two distinct edges `{u, v}`, `{u, w}` incident to `u` in an EMST satisfy
   `2 * ⟪P v - P u, P w - P u⟫_ℝ ≤ ‖P v - P u‖ * ‖P w - P u‖`, their normalized directions are
   at distance `≥ 1`, and for injective `P` every vertex has degree `≤ 3^d` in `T`.
5. **Exact Linear-Time EMST for Collinear Point Sets in `ℝ^d`**:
   If `n ≥ 1` and `P i = p₀ + (t i) • dir` with `Monotone t`, then `pathGraph n` is an exact
   EMST of `P` with total weight `(t ⟨n - 1, _⟩ - t ⟨0, _⟩) * ‖dir‖`. -/
theorem main :
    (∀ {d n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin d)) (T : SimpleGraph (Fin n)),
      IsEMST P T →
      (∀ u v a b : Fin n, T.Adj u v →
        (T.deleteEdges {s(u, v)}).Reachable u a →
        (T.deleteEdges {s(u, v)}).Reachable v b →
        dist (P u) (P v) ≤ dist (P a) (P b)) ∧
      (∀ u v w : Fin n, T.Adj u v →
        dist (P u) (P v) ≤ max (dist (P u) (P w)) (dist (P v) (P w)) ∧
        dist (P u) (P v) ^ 2 ≤ dist (P u) (P w) ^ 2 + dist (P v) (P w) ^ 2) ∧
      (∀ u v : Fin n, u ≠ v →
        (∀ w : Fin n, w ≠ u → w ≠ v → dist (P u) (P v) < dist (P u) (P w)) →
        T.Adj u v) ∧
      (∀ u v w : Fin n, T.Adj u v → T.Adj u w → v ≠ w →
        2 * inner ℝ (P v - P u) (P w - P u) ≤ ‖P v - P u‖ * ‖P w - P u‖) ∧
      (Function.Injective P →
        ∀ u : Fin n, vertexDeg T u ≤ 3 ^ d)) ∧
    (∀ {d n : ℕ} (hn : 0 < n) (p₀ dir : EuclideanSpace ℝ (Fin d)) (t : Fin n → ℝ),
      Monotone t →
      let P : Fin n → EuclideanSpace ℝ (Fin d) := fun i => p₀ + t i • dir
      IsEMST P (pathGraph n) ∧
      totalWeight P (pathGraph n) = (t ⟨n - 1, by omega⟩ - t ⟨0, hn⟩) * ‖dir‖) := by
  sorry

end OMA.S_e_emst_3d
