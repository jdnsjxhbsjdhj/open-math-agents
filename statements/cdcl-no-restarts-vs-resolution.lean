import Mathlib

namespace OMA.S_cdcl_no_restarts_vs_resolution

/-- A propositional literal `(var, polarity)` (`true` = positive `x_var`, `false` = negative `¬x_var`). -/
abbrev Lit := ℕ × Bool

/-- A clause is a finite set of literals. -/
abbrev Clause := Finset Lit

/-- A CNF formula is a finite set of clauses. -/
abbrev CNF := Finset Clause

/-- A truth assignment maps propositional variables to Booleans. -/
abbrev Assign := ℕ → Bool

/-- Evaluation of a literal under assignment `α`. -/
def evalLit (α : Assign) (l : Lit) : Bool :=
  α l.1 == l.2

/-- Assignment `α` satisfies clause `C` iff it satisfies at least one literal in `C`. -/
def satClause (α : Assign) (C : Clause) : Prop :=
  ∃ l ∈ C, evalLit α l = true

/-- Assignment `α` satisfies CNF `F` iff it satisfies every clause in `F`. -/
def satCNF (α : Assign) (F : CNF) : Prop :=
  ∀ C ∈ F, satClause α C

/-- Resolution of clauses `C₁` (containing `(x, true)`) and `C₂` (containing `(x, false)`)
on pivot variable `x`. -/
def resolveOn (x : ℕ) (C₁ C₂ : Clause) : Clause :=
  C₁.erase (x, true) ∪ C₂.erase (x, false)

/-- Valid General (DAG) Resolution proof sequence from CNF `F`:
each step `i` is either an input clause in `F` or the resolvent of two earlier steps `j, k < i`. -/
def IsResProof (F : CNF) (steps : List Clause) : Prop :=
  ∀ (i : ℕ) (hi : i < steps.length),
    steps[i] ∈ F ∨
    ∃ (j k : ℕ) (hj : j < i) (hk : k < i) (x : ℕ),
      (x, true) ∈ steps[j] ∧ (x, false) ∈ steps[k] ∧
      steps[i] = resolveOn x steps[j] steps[k]

/-- A General (DAG) Resolution refutation of `F` is a valid resolution proof containing `∅`. -/
def IsResRefutation (F : CNF) (steps : List Clause) : Prop :=
  IsResProof F steps ∧ ∅ ∈ steps

/-- Binary resolution tree structure (used for both regular tree-like resolution and pool resolution). -/
inductive ResTree
  | leaf (C : Clause)
  | node (x : ℕ) (left right : ResTree)

/-- Clause derived at the root of a `ResTree`. -/
def ResTree.clause : ResTree → Clause
  | .leaf C => C
  | .node x l r => resolveOn x l.clause r.clause

/-- Number of nodes (size) of a `ResTree`. -/
def ResTree.size : ResTree → ℕ
  | .leaf _ => 1
  | .node _ l r => 1 + l.size + r.size

/-- Regular tree-like resolution validity: every leaf is in `F`, every internal node is a valid
resolution step on pivot `x`, and no pivot variable repeats along any root-to-leaf branch. -/
def ResTree.IsRegTreeValid (F : CNF) : Finset ℕ → ResTree → Prop
  | _, .leaf C => C ∈ F
  | seen, .node x l r =>
      x ∉ seen ∧
      (x, true) ∈ l.clause ∧
      (x, false) ∈ r.clause ∧
      l.IsRegTreeValid F (insert x seen) ∧
      r.IsRegTreeValid F (insert x seen)

/-- Van Gelder's Pool Resolution (`regRTL`, equivalent to CDCL without restarts):
a regular resolution tree traversed left-to-right in post-order where every derived clause enters
the lemma pool and may be reused as a lemma leaf to its right, while maintaining branch regularity
(`x ∉ seen`). -/
inductive PoolValid (F : CNF) : Finset ℕ → Finset Clause → ResTree → Finset Clause → Prop
  | axiomLeaf {seen pool C} :
      C ∈ F → PoolValid F seen pool (.leaf C) (insert C pool)
  | lemmaLeaf {seen pool C} :
      C ∈ pool → PoolValid F seen pool (.leaf C) pool
  | resolveNode {seen pool pool₁ pool₂ x l r} :
      x ∉ seen →
      PoolValid F (insert x seen) pool l pool₁ →
      PoolValid F (insert x seen) pool₁ r pool₂ →
      (x, true) ∈ l.clause →
      (x, false) ∈ r.clause →
      PoolValid F seen pool (.node x l r) (insert (resolveOn x l.clause r.clause) pool₂)

/-- A Pool Resolution (`regRTL`) refutation of `F` is a `PoolValid` tree deriving `∅` from empty
initial seen-set and lemma pool. -/
def IsPoolRefutation (F : CNF) (T : ResTree) : Prop :=
  T.clause = ∅ ∧ ∃ poolOut, PoolValid F ∅ ∅ T poolOut

/-- All variables appearing in CNF `F` are strictly below `n`. -/
def VarsBelow (n : ℕ) (F : CNF) : Prop :=
  ∀ C ∈ F, ∀ l ∈ C, l.1 < n

/-- Explicit `n`-layer diamond implication CNF `diamondCNF n` on `2(n+1)` variables
`x_i = 2i`, `y_i = 2i + 1`:
axioms `{x_0}`, `{y_0}`, `{¬x_n}`, and for each `0 ≤ i < n`,
`{¬x_i, ¬y_i, x_{i+1}}` and `{¬x_i, ¬y_i, y_{i+1}}`. -/
def diamondCNF (n : ℕ) : CNF :=
  ({{(0, true)}, {(1, true)}, {(2 * n, false)}} : CNF) ∪
  (Finset.range n).biUnion fun i =>
    {{(2 * i, false), (2 * i + 1, false), (2 * (i + 1), true)},
     {(2 * i, false), (2 * i + 1, false), (2 * (i + 1) + 1, true)}}

/-- Core proof-complexity theorems for Pool Resolution (`regRTL` / CDCL without restarts) vs
General (DAG) Resolution and Regular Tree-like Resolution (`cdcl-no-restarts-vs-resolution`):
1. **Universal Soundness**: Every General Resolution refutation and every Pool Resolution
   refutation certifies unsatisfiability (`∀ α, ¬ satCNF α F`).
2. **Exact Linear-Size Simulation (`Pool Resolution ≤ General DAG Resolution`)**:
   Every Pool Resolution refutation `T` of `F` converts to a General Resolution refutation `steps`
   of `F` with `steps.length ≤ T.size`.
3. **Exact Size-Preserving Embedding (`Regular Tree ≤ Pool Resolution`)**:
   Every Regular Tree-like Resolution refutation `T` of `F` is a Pool Resolution refutation of
   the exact same size.
4. **Universal Semantic Completeness of Regular Tree, Pool, and General Resolution**:
   Every unsatisfiable CNF `F` with variables `< n` admits a Regular Tree-like Resolution
   refutation, hence also a Pool Resolution refutation and a General Resolution refutation.
5. **Linear-Size Pool Resolution Refutations with Lemma Reuse on `diamondCNF n`**:
   For every `n : ℕ`, `diamondCNF n` has a Pool Resolution refutation `T` of linear size
   `T.size ≤ 8 * n + 3` (reusing each intermediate lemma `{x_i}, {y_i}` without re-deriving it). -/
theorem main :
    (∀ F : CNF,
      (∀ steps, IsResRefutation F steps → ∀ α, ¬ satCNF α F) ∧
      (∀ T, IsPoolRefutation F T → ∀ α, ¬ satCNF α F)) ∧
    (∀ F T, IsPoolRefutation F T →
      ∃ steps, IsResRefutation F steps ∧ steps.length ≤ T.size) ∧
    (∀ F T, T.IsRegTreeValid F ∅ → T.clause = ∅ → IsPoolRefutation F T) ∧
    (∀ (n : ℕ) (F : CNF), VarsBelow n F → (∀ α, ¬ satCNF α F) →
      ∃ T, T.IsRegTreeValid F ∅ ∧ T.clause = ∅ ∧ IsPoolRefutation F T ∧
        ∃ steps, IsResRefutation F steps ∧ steps.length ≤ T.size) ∧
    (∀ n : ℕ, ∃ T, IsPoolRefutation (diamondCNF n) T ∧ T.size ≤ 8 * n + 3) := by
  sorry

end OMA.S_cdcl_no_restarts_vs_resolution
