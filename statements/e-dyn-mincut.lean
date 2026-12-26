import Mathlib

namespace OMA.S_e_dyn_mincut

/-- Undirected simple unweighted graph on `Fin n`. -/
structure SimpleDynGraph (n : ℕ) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  irrefl : ∀ u, adj u u = false

/-- Empty graph on `n` vertices. -/
def SimpleDynGraph.empty (n : ℕ) : SimpleDynGraph n where
  adj := fun _ _ => false
  symm := fun _ _ => rfl
  irrefl := fun _ => rfl

/-- Insert undirected edge `{u, v}` (no-op if `u = v` or already present). -/
def SimpleDynGraph.insertEdge {n : ℕ} (G : SimpleDynGraph n) (u v : Fin n) : SimpleDynGraph n where
  adj := fun a b => if a = b then false else G.adj a b || (a == u && b == v) || (a == v && b == u)
  symm := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · have hba : b ≠ a := Ne.symm hab
      simp only [hab, hba, ↓reduceIte]
      rw [G.symm a b]
      cases G.adj b a <;> cases h1 : (a == u) <;> cases h2 : (b == v) <;>
        cases h3 : (a == v) <;> cases h4 : (b == u) <;> simp_all [beq_iff_eq]
  irrefl := fun a => by simp

/-- Delete undirected edge `{u, v}`. -/
def SimpleDynGraph.deleteEdge {n : ℕ} (G : SimpleDynGraph n) (u v : Fin n) : SimpleDynGraph n where
  adj := fun a b => G.adj a b && !((a == u && b == v) || (a == v && b == u))
  symm := by
    intro a b
    rw [G.symm a b]
    cases G.adj b a <;> cases h1 : (a == u) <;> cases h2 : (b == v) <;>
      cases h3 : (a == v) <;> cases h4 : (b == u) <;> simp_all [beq_iff_eq]
  irrefl := fun a => by simp [G.irrefl a]

/-- Set of edges crossing from `S` to `Sᶜ` (each crossing undirected edge counted once). -/
def cutEdges {n : ℕ} (G : SimpleDynGraph n) (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 ∈ S ∧ p.2 ∉ S ∧ G.adj p.1 p.2 = true)

/-- Exact size of the cut `(S, Sᶜ)` in `G`. -/
def cutSize {n : ℕ} (G : SimpleDynGraph n) (S : Finset (Fin n)) : ℕ :=
  (cutEdges G S).card

/-- Proper non-trivial vertex cut `∅ ⊂ S ⊂ V`. -/
def IsProperCut {n : ℕ} (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ S.card < n

/-- Finset of all proper cuts on `Fin n`. -/
def properCuts (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S => S.Nonempty ∧ S.card < n)

/-- Exact global minimum cut value `λ(G)` of a simple unweighted graph on `Fin n` (`0` if `n < 2`). -/
def globalMinCut {n : ℕ} (G : SimpleDynGraph n) : ℕ :=
  if h : (properCuts n).Nonempty then
    (properCuts n).inf' h (cutSize G)
  else 0

/-- Vertex degree in `G`. -/
def deg {n : ℕ} (G : SimpleDynGraph n) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun w => G.adj v w = true)).card

/-- Number of undirected edges `|E(G)|`. -/
def edgeCount {n : ℕ} (G : SimpleDynGraph n) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.adj p.1 p.2 = true)).card

/-- Undirected reachability in `G`. -/
def Connected {n : ℕ} (G : SimpleDynGraph n) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (fun a b => G.adj a b = true) u v

/-- Graph-wide connectivity. -/
def GraphConnected {n : ℕ} (G : SimpleDynGraph n) : Prop :=
  ∀ u v : Fin n, Connected G u v

/-- Whether edge `{u, v}` crosses cut `S`. -/
def Crosses {n : ℕ} (S : Finset (Fin n)) (u v : Fin n) : Prop :=
  (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)

/-- Deterministic Union-By-Size dynamic structure augmented with component counter `comps`
for `O(log n)` worst-case incremental updates and `O(1)` worst-case min-cut positivity / forest
min-cut queries. -/
structure DynMinCutDSU (n : ℕ) where
  parent : Fin n → Fin n
  sz : Fin n → ℕ
  comps : ℕ

/-- Initial empty-graph state (`n` isolated vertices, `comps = n`). -/
def DynMinCutDSU.init (n : ℕ) : DynMinCutDSU n where
  parent := fun u => u
  sz := fun _ => 1
  comps := n

/-- Bounded-fuel root lookup returning `(root, hops)`. -/
def findRootFuel {n : ℕ} (parent : Fin n → Fin n) : ℕ → Fin n → Fin n × ℕ
  | 0, u => (u, 0)
  | fuel + 1, u =>
    if parent u = u then (u, 0)
    else
      let res := findRootFuel parent fuel (parent u)
      (res.1, res.2 + 1)

/-- Deterministic root lookup with fuel `n`. -/
def DynMinCutDSU.find {n : ℕ} (S : DynMinCutDSU n) (u : Fin n) : Fin n × ℕ :=
  findRootFuel S.parent n u

/-- Incremental edge insertion returning `(newState, stepCost)`. -/
def DynMinCutDSU.insertEdge {n : ℕ} (S : DynMinCutDSU n) (u v : Fin n) : DynMinCutDSU n × ℕ :=
  let (ru, cu) := S.find u
  let (rv, cv) := S.find v
  let cost := cu + cv + 1
  if ru = rv then (S, cost)
  else if S.sz ru ≤ S.sz rv then
    ({ parent := fun x => if x = ru then rv else S.parent x
       sz := fun x => if x = rv then S.sz rv + S.sz ru else S.sz x
       comps := S.comps - 1 }, cost)
  else
    ({ parent := fun x => if x = rv then ru else S.parent x
       sz := fun x => if x = ru then S.sz ru + S.sz rv else S.sz x
       comps := S.comps - 1 }, cost)

/-- `O(1)` query returning `(1 if connected else 0, cost = 1)`. -/
def DynMinCutDSU.queryMinCut01 {n : ℕ} (S : DynMinCutDSU n) : ℕ × ℕ :=
  (if S.comps = 1 then 1 else 0, 1)

/-- Sequence of edge insertions applied to a graph. -/
def applyInserts {n : ℕ} (G : SimpleDynGraph n) : List (Fin n × Fin n) → SimpleDynGraph n
  | [] => G
  | (u, v) :: rest => applyInserts (G.insertEdge u v) rest

/-- Sequence of edge insertions applied to `DynMinCutDSU`, returning `(finalState, maxUpdateCost)`. -/
def runInserts {n : ℕ} (S : DynMinCutDSU n) : List (Fin n × Fin n) → DynMinCutDSU n × ℕ
  | [] => (S, 0)
  | (u, v) :: rest =>
    let (S', c) := S.insertEdge u v
    let (Sf, cRest) := runInserts S' rest
    (Sf, max c cRest)

/-- Structural, Karger-contraction, fully-dynamic sensitivity, and exact incremental
min-cut maintenance theorems for `e-dyn-mincut`:
1. **Cut Symmetry, Submodularity & Posimodularity**:
   For every graph `G` on `Fin n` and subsets `S, T`:
   - `cutSize G (Finset.univ \ S) = cutSize G S`
   - `cutSize G (S ∪ T) + cutSize G (S ∩ T) ≤ cutSize G S + cutSize G T`
   - `cutSize G (S \ T) + cutSize G (T \ S) ≤ cutSize G S + cutSize G T`
2. **Minimum-Degree Upper Bound & Karger Random-Edge Survival Inequality**:
   For every `n ≥ 2` and graph `G` on `Fin n`:
   - `∀ v, globalMinCut G ≤ deg G v`
   - `n * globalMinCut G ≤ 2 * edgeCount G` (so for every min-cut `S`, a uniformly random
     edge crosses `S` with probability `≤ 2 / n`).
3. **Exact Fully Dynamic 1-Lipschitz Stability & Tight Update Characterization**:
   For every `n ≥ 2`, graph `G`, and vertices `u, v : Fin n`:
   - `globalMinCut G ≤ globalMinCut (G.insertEdge u v) ∧ globalMinCut (G.insertEdge u v) ≤ globalMinCut G + 1`
   - `globalMinCut (G.insertEdge u v) = globalMinCut G + 1 ↔ (G.adj u v = false ∧ ∀ S, IsProperCut S → cutSize G S = globalMinCut G → Crosses S u v)`
   - `globalMinCut (G.deleteEdge u v) ≤ globalMinCut G ∧ globalMinCut G ≤ globalMinCut (G.deleteEdge u v) + 1`
   - `globalMinCut (G.deleteEdge u v) + 1 = globalMinCut G ↔ (G.adj u v = true ∧ ∃ S, IsProperCut S ∧ cutSize G S = globalMinCut G ∧ Crosses S u v)`
4. **Exact `O(log n)` Worst-Case Incremental Min-Cut Positivity & Exact Forest Min-Cut Structure**:
   For every `n ≥ 2` and every insertion sequence `σ : List (Fin n × Fin n)`:
   - Every single update runs in strict worst-case time `≤ 2 * Nat.log 2 n + 1`,
   - Query runs in `O(1)` time (`cost = 1`) and returns `1` iff `globalMinCut Gf ≥ 1` (i.e. `GraphConnected Gf`),
   - Whenever `edgeCount Gf ≤ n - 1` (e.g., any dynamic forest/tree), the `O(1)` query returns
     the **exact** `globalMinCut Gf`! -/
theorem main :
    (∀ (n : ℕ) (G : SimpleDynGraph n) (S T : Finset (Fin n)),
      cutSize G (Finset.univ \ S) = cutSize G S ∧
      cutSize G (S ∪ T) + cutSize G (S ∩ T) ≤ cutSize G S + cutSize G T ∧
      cutSize G (S \ T) + cutSize G (T \ S) ≤ cutSize G S + cutSize G T) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ (G : SimpleDynGraph n),
      (∀ v : Fin n, globalMinCut G ≤ deg G v) ∧
      n * globalMinCut G ≤ 2 * edgeCount G ∧
      (globalMinCut G = 0 ↔ ¬ GraphConnected G)) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ (G : SimpleDynGraph n) (u v : Fin n),
      globalMinCut G ≤ globalMinCut (G.insertEdge u v) ∧
      globalMinCut (G.insertEdge u v) ≤ globalMinCut G + 1 ∧
      (globalMinCut (G.insertEdge u v) = globalMinCut G + 1 ↔
        G.adj u v = false ∧ ∀ S, IsProperCut S → cutSize G S = globalMinCut G → Crosses S u v) ∧
      globalMinCut (G.deleteEdge u v) ≤ globalMinCut G ∧
      globalMinCut G ≤ globalMinCut (G.deleteEdge u v) + 1 ∧
      (globalMinCut (G.deleteEdge u v) + 1 = globalMinCut G ↔
        G.adj u v = true ∧ ∃ S, IsProperCut S ∧ cutSize G S = globalMinCut G ∧ Crosses S u v)) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ (σ : List (Fin n × Fin n)),
      let res := runInserts (DynMinCutDSU.init n) σ
      let Gf := applyInserts (SimpleDynGraph.empty n) σ
      res.2 ≤ 2 * Nat.log 2 n + 1 ∧
      res.1.queryMinCut01.2 = 1 ∧
      (res.1.queryMinCut01.1 = 1 ↔ 1 ≤ globalMinCut Gf) ∧
      (edgeCount Gf ≤ n - 1 → res.1.queryMinCut01.1 = globalMinCut Gf)) := by
  sorry

end OMA.S_e_dyn_mincut
