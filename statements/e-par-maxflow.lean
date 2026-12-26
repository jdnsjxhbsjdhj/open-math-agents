import Mathlib

namespace OMA.S_e_par_maxflow

open scoped BigOperators

/-- Integer-capacity directed flow network on `Fin n` with capacity matrix `cap`. -/
abbrev CapMatrix (n : ℕ) := Fin n → Fin n → ℕ

/-- Skew-symmetric integer flow matrix `f : Fin n → Fin n → ℤ`. -/
abbrev FlowMatrix (n : ℕ) := Fin n → Fin n → ℤ

/-- Net flow leaving vertex `s` (the value of flow `f`). -/
def flowVal {n : ℕ} (f : FlowMatrix n) (s : Fin n) : ℤ :=
  ∑ w : Fin n, f s w

/-- Valid integer `s`-`t` flow in capacity network `cap`: skew-symmetric, capacity-bounded,
and satisfying flow conservation at every internal vertex `v ≠ s, t`. -/
def IsValidFlow {n : ℕ} (cap : CapMatrix n) (s t : Fin n) (f : FlowMatrix n) : Prop :=
  (∀ u v, f u v = -f v u) ∧
  (∀ u v, f u v ≤ (cap u v : ℤ)) ∧
  (∀ v, v ≠ s → v ≠ t → ∑ w : Fin n, f v w = 0)

/-- Residual capacity of directed arc `(u, v)` under flow `f`. -/
def resCap {n : ℕ} (cap : CapMatrix n) (f : FlowMatrix n) (u v : Fin n) : ℤ :=
  (cap u v : ℤ) - f u v

/-- Residual graph adjacency relation: `(u, v)` has strictly positive residual capacity. -/
def resAdj {n : ℕ} (cap : CapMatrix n) (f : FlowMatrix n) (u v : Fin n) : Prop :=
  0 < resCap cap f u v

/-- Net flow crossing an `s`-`t` cut `(S, Sᶜ)`. -/
def cutFlow {n : ℕ} (f : FlowMatrix n) (S : Finset (Fin n)) : ℤ :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, f u v

/-- Total capacity crossing an `s`-`t` cut `(S, Sᶜ)`. -/
def cutCap {n : ℕ} (cap : CapMatrix n) (S : Finset (Fin n)) : ℤ :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, (cap u v : ℤ)

/-- An `s`-`t` cut `S : Finset (Fin n)` separates source `s ∈ S` from sink `t ∉ S`. -/
def IsSTCut {n : ℕ} (s t : Fin n) (S : Finset (Fin n)) : Prop :=
  s ∈ S ∧ t ∉ S

/-- A valid residual flow `g` in the residual network of `(cap, f)`: skew-symmetric, bounded by
`resCap cap f`, and conserved at all internal vertices. -/
def IsResidualFlow {n : ℕ} (cap : CapMatrix n) (s t : Fin n)
    (f g : FlowMatrix n) : Prop :=
  (∀ u v, g u v = -g v u) ∧
  (∀ u v, g u v ≤ resCap cap f u v) ∧
  (∀ v, v ≠ s → v ≠ t → ∑ w : Fin n, g v w = 0)

/-- Pointwise sum `f + g` of two flow matrices. -/
def addFlow {n : ℕ} (f g : FlowMatrix n) : FlowMatrix n :=
  fun u v => f u v + g u v

/-- Predicate that directed graph `G` has a walk of length `k` from `u` to `v`. -/
def HasWalkLen {n : ℕ} (G : Fin n → Fin n → Prop) : ℕ → Fin n → Fin n → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w : Fin n, HasWalkLen G k u w ∧ G w v

/-- Shortest-path hop distance from `s` to `u` in `G`, capped at `n` when `u` is unreachable. -/
noncomputable def graphDist {n : ℕ} (G : Fin n → Fin n → Prop) (s u : Fin n) : ℕ := by
  classical
  exact if h : ∃ k < n, HasWalkLen G k s u then Nat.find h else n

/-- Predicate that a list of vertices `p` is a valid directed walk in `G` from `s` to `t`. -/
def IsWalk {n : ℕ} (G : Fin n → Fin n → Prop) : Fin n → Fin n → List (Fin n) → Prop
  | s, t, [v] => v = s ∧ v = t
  | s, t, a :: b :: rest => a = s ∧ G a b ∧ IsWalk G b t (b :: rest)
  | _, _, [] => False

/-- Directed consecutive edge list of a vertex path. -/
def pathEdges {n : ℕ} : List (Fin n) → List (Fin n × Fin n)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: pathEdges (b :: rest)

/-- A Dinic / parallel level-graph blocking flow `g` in the residual network of `(cap, f)`:
1. `g` is a valid residual flow (`IsResidualFlow cap s t f g`);
2. every positively routed arc `(u, v)` (`0 < g u v`) lies on the shortest-path level DAG
   (`graphDist (resAdj cap f) s v = graphDist (resAdj cap f) s u + 1`);
3. **blocking property**: every shortest `s`-`t` path `p` in `resAdj cap f`
   (of length `p.length = graphDist (resAdj cap f) s t + 1`) contains at least one saturated
   arc `(u, v) ∈ pathEdges p` with `g u v = resCap cap f u v`. -/
def IsBlockingFlow {n : ℕ} (cap : CapMatrix n) (s t : Fin n)
    (f g : FlowMatrix n) : Prop :=
  IsResidualFlow cap s t f g ∧
  (∀ u v : Fin n, 0 < g u v →
    graphDist (resAdj cap f) s v = graphDist (resAdj cap f) s u + 1) ∧
  (∀ p : List (Fin n),
    IsWalk (resAdj cap f) s t p →
    p.length = graphDist (resAdj cap f) s t + 1 →
    ∃ e ∈ pathEdges p, g e.1 e.2 = resCap cap f e.1 e.2)

/-- Core structural, duality, and parallel blocking-flow theorems for exact integer maximum flow
(`e-par-maxflow`):
1. **Cut-Flow Identity & Weak Duality**: For every valid flow `f` and `s`-`t` cut `S`,
   `flowVal f s = cutFlow f S` and `flowVal f s ≤ cutCap cap S`.
2. **Residual Flow Superposition**: Adding any valid residual flow `g` to a valid flow `f`
   yields a valid flow `addFlow f g` with `flowVal (addFlow f g) s = flowVal f s + flowVal g s`.
3. **Exact Max-Flow Min-Cut Characterization & Constructive Integer Existence**:
   - If `t` is unreachable from `s` in `resAdj cap f` (`graphDist (resAdj cap f) s t = n`),
     then there exists an `s`-`t` cut `S` with `flowVal f s = cutCap cap S` (so `f` is optimal).
   - For every finite integer capacity network `(cap, s, t)` with `s ≠ t`, there exist an exact
     integer maximum flow `f*` and a minimum `s`-`t` cut `S*` satisfying
     `flowVal f* s = cutCap cap S*` (and hence `flowVal f s ≤ flowVal f* s` for all valid `f`).
4. **Dinic Parallel Blocking-Flow Phase Progress & `< n`-Phase Exact Convergence**:
   - Augmenting any valid flow `f` by any level-graph blocking flow `g` never decreases any
     residual shortest-path distance (`graphDist (resAdj cap f) s w ≤ graphDist (resAdj cap (addFlow f g)) s w`),
     and strictly increases the `s`-`t` residual distance whenever `t` is reachable
     (`graphDist (resAdj cap f) s t < graphDist (resAdj cap (addFlow f g)) s t`).
   - Consequently, starting from any valid flow `f₀` (e.g. zero flow), any sequence of `n`
     blocking-flow phases `f₀, f₁, …, fₙ` (stopping once `t` is unreachable) MUST reach an
     exact integer maximum flow by phase `n` — completely independent of the capacity bound `U`. -/
theorem main :
    (∀ (n : ℕ) (cap : CapMatrix n) (s t : Fin n) (f : FlowMatrix n) (S : Finset (Fin n)),
      IsValidFlow cap s t f → IsSTCut s t S →
      flowVal f s = cutFlow f S ∧ flowVal f s ≤ cutCap cap S) ∧
    (∀ (n : ℕ) (cap : CapMatrix n) (s t : Fin n) (f g : FlowMatrix n),
      IsValidFlow cap s t f → IsResidualFlow cap s t f g →
      IsValidFlow cap s t (addFlow f g) ∧
      flowVal (addFlow f g) s = flowVal f s + flowVal g s) ∧
    (∀ (n : ℕ) (cap : CapMatrix n) (s t : Fin n) (f : FlowMatrix n),
      s ≠ t → IsValidFlow cap s t f → graphDist (resAdj cap f) s t = n →
      ∃ S : Finset (Fin n), IsSTCut s t S ∧ flowVal f s = cutCap cap S) ∧
    (∀ (n : ℕ) (cap : CapMatrix n) (s t : Fin n),
      s ≠ t →
      ∃ (f : FlowMatrix n) (S : Finset (Fin n)),
        IsValidFlow cap s t f ∧ IsSTCut s t S ∧
        flowVal f s = cutCap cap S ∧
        ∀ f' : FlowMatrix n, IsValidFlow cap s t f' → flowVal f' s ≤ flowVal f s) ∧
    (∀ (n : ℕ) (cap : CapMatrix n) (s t : Fin n) (f g : FlowMatrix n),
      IsValidFlow cap s t f → IsBlockingFlow cap s t f g →
      (∀ w : Fin n,
        graphDist (resAdj cap f) s w ≤ graphDist (resAdj cap (addFlow f g)) s w) ∧
      (graphDist (resAdj cap f) s t < n →
        graphDist (resAdj cap f) s t < graphDist (resAdj cap (addFlow f g)) s t)) ∧
    (∀ (n : ℕ) (cap : CapMatrix n) (s t : Fin n) (seq : Fin (n + 1) → FlowMatrix n),
      s ≠ t →
      IsValidFlow cap s t (seq 0) →
      (∀ i : Fin n,
        (graphDist (resAdj cap (seq i.castSucc)) s t = n ∧ seq i.succ = seq i.castSucc) ∨
        (∃ g : FlowMatrix n,
          IsBlockingFlow cap s t (seq i.castSucc) g ∧
          seq i.succ = addFlow (seq i.castSucc) g)) →
      IsValidFlow cap s t (seq (Fin.last n)) ∧
      ∀ f' : FlowMatrix n, IsValidFlow cap s t f' →
        flowVal f' s ≤ flowVal (seq (Fin.last n)) s) := by
  sorry

end OMA.S_e_par_maxflow
