import Mathlib

namespace OMA.S_e_incr_topo

open scoped BigOperators

/-- A directed graph on `Fin n` represented as an adjacency relation. -/
abbrev DiGraph (n : ℕ) := Fin n → Fin n → Prop

/-- The empty directed graph on `Fin n`. -/
def emptyGraph (n : ℕ) : DiGraph n := fun _ _ => False

/-- Directed graph obtained by inserting arc `(u, v)` into `G`. -/
def addEdge {n : ℕ} (G : DiGraph n) (u v : Fin n) : DiGraph n :=
  fun x y => G x y ∨ (x = u ∧ y = v)

/-- Directed graph formed by inserting a list of arcs `σ` starting from `G`. -/
def graphOfEdges {n : ℕ} (G : DiGraph n) : List (Fin n × Fin n) → DiGraph n
  | [] => G
  | e :: es => graphOfEdges (addEdge G e.1 e.2) es

/-- Reachability (`0` or more directed steps) in `G`. -/
def Reachable {n : ℕ} (G : DiGraph n) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen G

/-- Acyclicity of a directed graph `G`: no vertex reaches itself via a nonempty directed path. -/
def IsAcyclic {n : ℕ} (G : DiGraph n) : Prop :=
  ∀ u : Fin n, ¬ Relation.TransGen G u u

/-- A bijective topological ordering `ord : Fin n → Fin n` of `G`, supporting `O(1)` order
queries `ord u < ord v`. -/
def IsTopoOrder {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n) : Prop :=
  Function.Bijective ord ∧ ∀ u v : Fin n, G u v → (ord u : ℕ) < ord v

/-- The 4-block partition key used by the Marchetti-Spaccamela–Nanni–Rohnert (MNR) incremental
topological ordering update upon inserting a violated arc `(u, v)` with `ord v < ord u`:
- block `0`: unaffected prefix `ord w < ord v`
- block `1`: affected non-reachable vertices `ord v ≤ ord w ≤ ord u ∧ ¬ Reachable G v w`
- block `2`: affected forward-reachable vertices `ord v ≤ ord w ≤ ord u ∧ Reachable G v w`
- block `3`: unaffected suffix `ord u < ord w`. -/
noncomputable def mnrBlock {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n)
    (u v w : Fin n) : ℕ := by
  classical
  exact if (ord w : ℕ) < ord v then 0
        else if (ord u : ℕ) < ord w then 3
        else if Reachable G v w then 2
        else 1

/-- Strict linear order on `Fin n` induced lexicographically by `(mnrBlock, ord)`. -/
def mnrLt {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n) (u v x y : Fin n) : Prop :=
  mnrBlock G ord u v x < mnrBlock G ord u v y ∨
    (mnrBlock G ord u v x = mnrBlock G ord u v y ∧ (ord x : ℕ) < ord y)

/-- Raw new rank of vertex `w` under the MNR affected-region reordering. -/
noncomputable def mnrRank {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n)
    (u v w : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun z : Fin n => mnrLt G ord u v z w)).card

/-- Single-step MNR incremental topological ordering update upon inserting arc `(u, v)`.
If `ord u < ord v`, the existing ordering is returned unchanged in `0` relabelings;
otherwise vertices in `[ord v, ord u]` are stably partitioned with non-reachable before
forward-reachable. -/
noncomputable def mnrUpdate {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n)
    (u v : Fin n) : Fin n → Fin n := by
  classical
  exact if (ord u : ℕ) < ord v then ord
        else fun w =>
          if h : mnrRank G ord u v w < n then ⟨mnrRank G ord u v w, h⟩ else ord w

/-- Number of vertices whose topological rank changes in a single MNR update step. -/
noncomputable def mnrStepCost {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n)
    (u v : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w : Fin n => mnrUpdate G ord u v w ≠ ord w)).card

/-- Sequential execution of MNR incremental topological ordering over an arc insertion stream `σ`,
returning the final topological ordering. -/
noncomputable def mnrRun {n : ℕ} :
    DiGraph n → (Fin n → Fin n) → List (Fin n × Fin n) → (Fin n → Fin n)
  | _, ord, [] => ord
  | G, ord, e :: es =>
      mnrRun (addEdge G e.1 e.2) (mnrUpdate G ord e.1 e.2) es

/-- Total number of vertex relabelings performed by MNR across an arc insertion stream `σ`. -/
noncomputable def mnrTotalCost {n : ℕ} :
    DiGraph n → (Fin n → Fin n) → List (Fin n × Fin n) → ℕ
  | _, _, [] => 0
  | G, ord, e :: es =>
      mnrStepCost G ord e.1 e.2 +
        mnrTotalCost (addEdge G e.1 e.2) (mnrUpdate G ord e.1 e.2) es

/-- Predicate stating that `G` admits a directed path of length `k` ending at vertex `x`. -/
def HasPathLen {n : ℕ} (G : DiGraph n) : ℕ → Fin n → Prop
  | 0, _ => True
  | k + 1, x => ∃ y : Fin n, G y x ∧ HasPathLen G k y

/-- Longest-path level (depth) of vertex `x` in `G`, capped to `< n` (exact for all DAGs). -/
noncomputable def level {n : ℕ} (G : DiGraph n) (x : Fin n) : ℕ := by
  classical
  exact ((Finset.range n).filter (fun k => HasPathLen G k x)).sup id

/-- The directed chain graph `0 → 1 → ⋯ → n - 1` on `Fin n`. -/
def chainGraph (n : ℕ) : DiGraph n :=
  fun x y => (x : ℕ) + 1 = y

/-- Core structural and algorithmic theorems for incremental topological ordering (`e-incr-topo`):
1. **Acyclicity & Incremental Insertion Characterization**: Any graph with a topological ordering
   is acyclic, and inserting `(u, v)` into an acyclic graph `G` preserves acyclicity iff
   `¬ Reachable G v u`.
2. **Exact MNR Incremental Update Correctness, Locality, Monotonicity & Step Cost**:
   Given a valid topological order `ord` of `G` and an acyclic insertion `(u, v)`:
   - `mnrUpdate G ord u v` is a valid bijective topological ordering of `addEdge G u v`;
   - if `ord u < ord v`, then `mnrUpdate G ord u v = ord` and `mnrStepCost G ord u v = 0`;
   - if `ord v ≤ ord u`, every vertex outside `[ord v, ord u]` keeps its exact rank, every
     affected non-reachable vertex shifts weakly left (`ord' w ≤ ord w`), every affected
     forward-reachable vertex shifts weakly right (`ord w ≤ ord' w`), and
     `mnrStepCost G ord u v ≤ ord u - ord v + 1 ≤ n`.
3. **Full Incremental Stream Maintenance (`O(mn)` Total Relabelings) & Constructive Existence**:
   For any sequence `σ` of arc insertions whose final graph `graphOfEdges (emptyGraph n) σ` is
   acyclic, `mnrRun (emptyGraph n) id σ` is a valid topological ordering of the final DAG with
   total relabeling cost `mnrTotalCost (emptyGraph n) id σ ≤ σ.length * n`; as a corollary,
   every finite acyclic graph on `Fin n` admits a bijective topological ordering.
4. **BFGT / Haeupler–Tarjan Longest-Path Level Potential & Tight `n(n-1)/2` Amortized Bound**:
   For every acyclic graph `G` on `Fin n`, `level G x < n` and `G y x → level G y < level G x`;
   levels are monotone under arc insertion; across any monotone chain of `m` acyclic updates
   `G₀ ⊆ G₁ ⊆ ⋯ ⊆ Gₘ`, the total number of vertex level increments satisfies
   `∑ t : Fin m, ∑ x : Fin n, (level (G t.succ) x - level (G t.castSucc) x) ≤ n * (n - 1) / 2`;
   and this bound is tight, attained by the directed chain graph `chainGraph n`. -/
theorem main :
    (∀ (n : ℕ) (G : DiGraph n) (ord : Fin n → Fin n),
      IsTopoOrder G ord → IsAcyclic G) ∧
    (∀ (n : ℕ) (G : DiGraph n) (u v : Fin n),
      IsAcyclic G → (IsAcyclic (addEdge G u v) ↔ ¬ Reachable G v u)) ∧
    (∀ (n : ℕ) (G : DiGraph n) (ord : Fin n → Fin n) (u v : Fin n),
      IsTopoOrder G ord → ¬ Reachable G v u →
      IsTopoOrder (addEdge G u v) (mnrUpdate G ord u v) ∧
      ((ord u : ℕ) < ord v →
        mnrUpdate G ord u v = ord ∧ mnrStepCost G ord u v = 0) ∧
      ((ord v : ℕ) ≤ ord u →
        (∀ w : Fin n, ((ord w : ℕ) < ord v ∨ (ord u : ℕ) < ord w) →
          mnrUpdate G ord u v w = ord w) ∧
        (∀ w : Fin n, (ord v : ℕ) ≤ ord w → (ord w : ℕ) ≤ ord u → ¬ Reachable G v w →
          (mnrUpdate G ord u v w : ℕ) ≤ ord w) ∧
        (∀ w : Fin n, (ord v : ℕ) ≤ ord w → (ord w : ℕ) ≤ ord u → Reachable G v w →
          (ord w : ℕ) ≤ mnrUpdate G ord u v w) ∧
        mnrStepCost G ord u v ≤ (ord u : ℕ) - (ord v : ℕ) + 1 ∧
        mnrStepCost G ord u v ≤ n)) ∧
    (∀ (n : ℕ) (σ : List (Fin n × Fin n)),
      IsAcyclic (graphOfEdges (emptyGraph n) σ) →
      IsTopoOrder (graphOfEdges (emptyGraph n) σ) (mnrRun (emptyGraph n) id σ) ∧
      mnrTotalCost (emptyGraph n) id σ ≤ σ.length * n) ∧
    (∀ (n : ℕ) (G : DiGraph n), IsAcyclic G → ∃ ord : Fin n → Fin n, IsTopoOrder G ord) ∧
    (∀ (n : ℕ) (G : DiGraph n), IsAcyclic G →
      (∀ x : Fin n, level G x < n) ∧
      (∀ y x : Fin n, G y x → level G y < level G x)) ∧
    (∀ (n m : ℕ) (G : Fin (m + 1) → DiGraph n),
      (∀ t : Fin m, ∀ x y : Fin n, G t.castSucc x y → G t.succ x y) →
      IsAcyclic (G (Fin.last m)) →
      (∀ t : Fin m, ∀ x : Fin n, level (G t.castSucc) x ≤ level (G t.succ) x) ∧
      ∑ t : Fin m, ∑ x : Fin n, (level (G t.succ) x - level (G t.castSucc) x) ≤
        n * (n - 1) / 2) ∧
    (∀ (n : ℕ),
      IsAcyclic (chainGraph n) ∧
      ∑ x : Fin n, level (chainGraph n) x = n * (n - 1) / 2) := by
  sorry

end OMA.S_e_incr_topo
