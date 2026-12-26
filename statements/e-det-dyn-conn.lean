import Mathlib

namespace OMA.S_e_det_dyn_conn

/-- Undirected simple graph on `Fin n` represented by a symmetric irreflexive adjacency function. -/
structure DynGraph (n : ℕ) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  irrefl : ∀ u, adj u u = false

/-- Empty graph on `n` vertices. -/
def DynGraph.empty (n : ℕ) : DynGraph n where
  adj := fun _ _ => false
  symm := fun _ _ => rfl
  irrefl := fun _ => rfl

/-- Insert undirected edge `{u, v}` (no-op if `u = v`). -/
def DynGraph.insertEdge {n : ℕ} (G : DynGraph n) (u v : Fin n) : DynGraph n where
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
def DynGraph.deleteEdge {n : ℕ} (G : DynGraph n) (u v : Fin n) : DynGraph n where
  adj := fun a b => G.adj a b && !((a == u && b == v) || (a == v && b == u))
  symm := by
    intro a b
    rw [G.symm a b]
    cases G.adj b a <;> cases h1 : (a == u) <;> cases h2 : (b == v) <;>
      cases h3 : (a == v) <;> cases h4 : (b == u) <;> simp_all [beq_iff_eq]
  irrefl := fun a => by simp [G.irrefl a]

/-- Undirected graph connectivity (`u` and `v` are in the same connected component of `G`). -/
def Connected {n : ℕ} (G : DynGraph n) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (fun a b => G.adj a b = true) u v

/-- Deterministic Union-By-Size forest state for incremental dynamic connectivity on `Fin n`:
`parent` stores parent pointers (roots satisfy `parent r = r`), `sz` stores subtree sizes. -/
structure DSUState (n : ℕ) where
  parent : Fin n → Fin n
  sz : Fin n → ℕ

/-- Initial empty-graph Union-By-Size state (`n` singleton components). -/
def DSUState.init (n : ℕ) : DSUState n where
  parent := fun u => u
  sz := fun _ => 1

/-- Bounded-fuel root lookup returning `(root, hops)` — deterministic pointer chasing with exact
worst-case hop counter. -/
def findRootFuel {n : ℕ} (parent : Fin n → Fin n) : ℕ → Fin n → Fin n × ℕ
  | 0, u => (u, 0)
  | fuel + 1, u =>
    if parent u = u then (u, 0)
    else
      let res := findRootFuel parent fuel (parent u)
      (res.1, res.2 + 1)

/-- Deterministic root lookup using `n` fuel (guaranteed to reach the root for any acyclic forest). -/
def DSUState.find {n : ℕ} (S : DSUState n) (u : Fin n) : Fin n × ℕ :=
  findRootFuel S.parent n u

/-- Deterministic Union-By-Size edge insertion returning `(newState, stepCost)`. -/
def DSUState.union {n : ℕ} (S : DSUState n) (u v : Fin n) : DSUState n × ℕ :=
  let (ru, cu) := S.find u
  let (rv, cv) := S.find v
  let cost := cu + cv + 1
  if ru = rv then (S, cost)
  else if S.sz ru ≤ S.sz rv then
    ({ parent := fun x => if x = ru then rv else S.parent x
       sz := fun x => if x = rv then S.sz rv + S.sz ru else S.sz x }, cost)
  else
    ({ parent := fun x => if x = rv then ru else S.parent x
       sz := fun x => if x = ru then S.sz ru + S.sz rv else S.sz x }, cost)

/-- Deterministic connectivity query returning `(answer, stepCost)`. -/
def DSUState.query {n : ℕ} (S : DSUState n) (u v : Fin n) : Bool × ℕ :=
  let (ru, cu) := S.find u
  let (rv, cv) := S.find v
  (ru == rv, cu + cv + 1)

/-- Incremental dynamic connectivity operation. -/
inductive IncOp (n : ℕ)
  | insert (u v : Fin n)
  | query (u v : Fin n)

/-- Execute a sequence of incremental dynamic connectivity operations on the reference graph. -/
def applyIncGraph {n : ℕ} (G : DynGraph n) : List (IncOp n) → DynGraph n
  | [] => G
  | .insert u v :: rest => applyIncGraph (G.insertEdge u v) rest
  | .query _ _ :: rest => applyIncGraph G rest

/-- Execute a sequence of incremental dynamic connectivity operations on `DSUState`, returning
`(finalState, maxWorstCaseOpCost, allQueriesCorrect)`. -/
def runDSU {n : ℕ} (G : DynGraph n) (S : DSUState n) : List (IncOp n) → DSUState n × ℕ × Prop
  | [] => (S, 0, True)
  | .insert u v :: rest =>
    let (S', c) := S.union u v
    let (Sf, cRest, okRest) := runDSU (G.insertEdge u v) S' rest
    (Sf, max c cRest, okRest)
  | .query u v :: rest =>
    let (ans, c) := S.query u v
    let (Sf, cRest, okRest) := runDSU G S rest
    (Sf, max c cRest, (ans = true ↔ Connected G u v) ∧ okRest)

/-- Core theorems for deterministic dynamic connectivity (`e-det-dyn-conn`):
1. **Deterministic `O(log n)` Worst-Case Incremental Dynamic Connectivity**:
   For EVERY `n : ℕ` and EVERY arbitrary sequence `σ : List (IncOp n)` of edge insertions and
   connectivity queries starting from the empty graph:
   - Every query answer produced online by Union-By-Size (`runDSU`) is **100% exact**
     (`ans = true ↔ Connected G u v`),
   - The final forest matches exact graph connectivity on all pairs `(u, v)`,
   - Every SINGLE operation (`insert` and `query`) has **strict worst-case cost**
     `≤ 2 * Nat.log 2 n + 1` (not amortized, zero randomization!).
2. **Fully-Dynamic Non-Tree Edge & Replacement-Path Cut Invariance Laws**:
   For EVERY graph `G : DynGraph n` and vertices `u, v : Fin n`:
   - Inserting an edge `{u, v}` between already-connected vertices (`Connected G u v`) preserves
     ALL pairwise connectivity (`∀ a b, Connected (G.insertEdge u v) a b ↔ Connected G a b`).
   - Deleting an edge `{u, v}` that has a replacement path in `G.deleteEdge u v`
     (`Connected (G.deleteEdge u v) u v`) preserves ALL pairwise connectivity
     (`∀ a b, Connected (G.deleteEdge u v) a b ↔ Connected G a b`).
   - Conversely, if deleting `{u, v}` disconnects some pair `(a, b)`, then `{u, v}` is a bridge
     disconnecting `u` and `v` (`¬ Connected (G.deleteEdge u v) u v`). -/
theorem main :
    (∀ (n : ℕ) (σ : List (IncOp n)),
      let res := runDSU (DynGraph.empty n) (DSUState.init n) σ
      let Gf := applyIncGraph (DynGraph.empty n) σ
      res.2.2 ∧
      res.2.1 ≤ 2 * Nat.log 2 n + 1 ∧
      (∀ u v : Fin n, (res.1.query u v).1 = true ↔ Connected Gf u v) ∧
      (∀ u v : Fin n, (res.1.query u v).2 ≤ 2 * Nat.log 2 n + 1)) ∧
    (∀ (n : ℕ) (G : DynGraph n) (u v : Fin n),
      (Connected G u v →
        ∀ a b : Fin n, Connected (G.insertEdge u v) a b ↔ Connected G a b) ∧
      (Connected (G.deleteEdge u v) u v →
        ∀ a b : Fin n, Connected (G.deleteEdge u v) a b ↔ Connected G a b) ∧
      ((∃ a b : Fin n, Connected G a b ∧ ¬ Connected (G.deleteEdge u v) a b) →
        ¬ Connected (G.deleteEdge u v) u v)) := by
  sorry

end OMA.S_e_det_dyn_conn
