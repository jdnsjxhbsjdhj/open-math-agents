import Mathlib

/-!
# Wang Tiling Compactness/Periodicity, SAT Self-Reducibility, and Karp Graph-Combinatorial Bridges

Source: https://mathoverflow.net/questions/283780

Motivated by the question on mathematical consequences of `P = NP` analogous to Wang's tiling
theorem (where periodicity implies decidability, hence undecidability implies aperiodic tilings),
this formalization establishes four foundational theorems linking decision procedures, explicit
witness construction, and combinatorial/graph-theoretic reductions:

1. **Wang's 1961 Tiling Compactness & Torus-Periodicity Theorem**:
   - For any finite Wang tileset `T` with horizontal/vertical matching relations `(hM, vM)`,
     `T` admits a valid tiling of the full plane `ℤ × ℤ` **if and only if** for every `n : ℕ`,
     `T` admits a valid tiling of the finite square `[-n, n] × [-n, n]` (via Tychonoff
     compactness of `ℤ × ℤ → T`).
   - For any positive periods `p, q > 0`, `T` admits a `(p, q)`-periodic tiling of `ℤ × ℤ`
     **if and only if** `T` admits a valid tiling of the finite discrete torus `ZMod p × ZMod q`.

2. **Search-to-Decision Self-Reducibility for CNF-SAT**:
   Given any sound-and-complete Boolean decision oracle for CNF satisfiability, the deterministic
   adaptive self-reduction `satWitness` makes exactly `n` oracle queries on any `n`-variable
   satisfiable CNF formula `φ` and outputs an explicit satisfying assignment `a : Fin n → Bool`.

3. **Karp's Polynomial-Size Combinatorial Reductions (`k`-Coloring ↔ SAT and 3-SAT ↔ Clique)**:
   - For every finite simple graph `G` on `Fin n` and `k : ℕ`, `G` is `k`-colorable **if and
     only if** the explicit CNF formula `coloringCNF G k` on `Fin n × Fin k` variables is
     satisfiable.
   - For every `m`-clause 3-CNF formula `φ` on `Fin n` variables, `φ` is satisfiable **if and
     only if** the explicit `3m`-vertex graph `cliqueGraph φ` contains an `m`-clique.

4. **Chromatic Number Monotonicity, Clique Lower Bound, and Exact Characterization**:
   Every graph `G` on `Fin n` has a unique minimum coloring number `χ(G) ≤ n` satisfying
   `Nonempty (G.Coloring (Fin k)) ↔ χ(G) ≤ k` for all `k`, and every clique `S` of `G` obeys
   `S.card ≤ χ(G)`.
-/

namespace OMA.S_mo_283780

/-- A full-plane tiling `f : ℤ × ℤ → T` is valid for matching relations `(hM, vM)` if every
horizontally adjacent pair satisfies `hM` and every vertically adjacent pair satisfies `vM`. -/
def IsValidPlaneTiling {T : Type*} (hM vM : T → T → Prop) (f : ℤ × ℤ → T) : Prop :=
  (∀ x y : ℤ, hM (f (x, y)) (f (x + 1, y))) ∧
  (∀ x y : ℤ, vM (f (x, y)) (f (x, y + 1)))

/-- A tiling `f : ℤ × ℤ → T` is valid on the finite box `[-n, n] × [-n, n]`. -/
def IsValidBoxTiling {T : Type*} (hM vM : T → T → Prop) (n : ℕ) (f : ℤ × ℤ → T) : Prop :=
  (∀ x y : ℤ, -(n : ℤ) ≤ x → x < (n : ℤ) → -(n : ℤ) ≤ y → y ≤ (n : ℤ) →
    hM (f (x, y)) (f (x + 1, y))) ∧
  (∀ x y : ℤ, -(n : ℤ) ≤ x → x ≤ (n : ℤ) → -(n : ℤ) ≤ y → y < (n : ℤ) →
    vM (f (x, y)) (f (x, y + 1)))

/-- A plane tiling `f : ℤ × ℤ → T` is `(p, q)`-periodic. -/
def IsPeriodicTiling {T : Type*} (p q : ℕ) (f : ℤ × ℤ → T) : Prop :=
  ∀ x y : ℤ, f (x + (p : ℤ), y) = f (x, y) ∧ f (x, y + (q : ℤ)) = f (x, y)

/-- A valid tiling of the finite discrete torus `ZMod p × ZMod q`. -/
def IsValidTorusTiling {T : Type*} (hM vM : T → T → Prop) (p q : ℕ)
    (g : ZMod p × ZMod q → T) : Prop :=
  (∀ a : ZMod p, ∀ b : ZMod q, hM (g (a, b)) (g (a + 1, b))) ∧
  (∀ a : ZMod p, ∀ b : ZMod q, vM (g (a, b)) (g (a, b + 1)))

/-- A Boolean literal over variable set `V`: `(v, true)` is `x_v`, `(v, false)` is `¬x_v`. -/
abbrev Lit (V : Type*) := V × Bool

/-- Evaluation of a literal under an assignment `a : V → Bool`. -/
def evalLit {V : Type*} (a : V → Bool) (l : Lit V) : Bool :=
  a l.1 == l.2

/-- A CNF clause (disjunction of literals) and CNF formula (conjunction of clauses). -/
abbrev Clause (V : Type*) := List (Lit V)
abbrev CNF (V : Type*) := List (Clause V)

/-- Evaluation of a clause under assignment `a`. -/
def evalClause {V : Type*} (a : V → Bool) (c : Clause V) : Bool :=
  c.any (evalLit a)

/-- Evaluation of a CNF formula under assignment `a`. -/
def evalCNF {V : Type*} (a : V → Bool) (φ : CNF V) : Bool :=
  φ.all (evalClause a)

/-- Satisfiability of a CNF formula. -/
def IsSat {V : Type*} (φ : CNF V) : Prop :=
  ∃ a : V → Bool, evalCNF a φ = true

/-- Restricting variable `0 : Fin (n + 1)` of a clause to Boolean `b`: returns `none` if the
clause is already satisfied, and `some c'` with variable `0` eliminated otherwise. -/
def restrictClause {n : ℕ} (b : Bool) (c : Clause (Fin (n + 1))) : Option (Clause (Fin n)) :=
  if c.any (fun l => l.1 == 0 && l.2 == b) then none
  else some (c.filterMap fun l => Fin.cases none (fun i => some (i, l.2)) l.1)

/-- Restricting variable `0 : Fin (n + 1)` of a CNF formula to Boolean `b`. -/
def restrictCNF {n : ℕ} (b : Bool) (φ : CNF (Fin (n + 1))) : CNF (Fin n) :=
  φ.filterMap (restrictClause b)

/-- Deterministic search-to-decision self-reduction returning `(assignment, queryCount)`. -/
def satWitness : ∀ (n : ℕ), (∀ m : ℕ, CNF (Fin m) → Bool) → CNF (Fin n) → (Fin n → Bool) × ℕ
  | 0, _, _ => (Fin.elim0, 0)
  | n + 1, oracle, φ =>
      if oracle n (restrictCNF true φ) then
        let res := satWitness n oracle (restrictCNF true φ)
        (Fin.cons true res.1, res.2 + 1)
      else
        let res := satWitness n oracle (restrictCNF false φ)
        (Fin.cons false res.1, res.2 + 1)

/-- Explicit polynomial-size CNF formula encoding `k`-colorability of a graph `G` on `Fin n`. -/
def coloringCNF {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    CNF (Fin n × Fin k) :=
  let existClauses : CNF (Fin n × Fin k) :=
    (List.finRange n).map fun u => (List.finRange k).map fun c => ((u, c), true)
  let edgeClauses : CNF (Fin n × Fin k) :=
    (List.finRange n).flatMap fun u =>
      (List.finRange n).flatMap fun v =>
        if G.Adj u v then
          (List.finRange k).map fun c => [((u, c), false), ((v, c), false)]
        else []
  existClauses ++ edgeClauses

/-- Satisfiability of an `m`-clause 3-CNF formula `φ : Fin m → Fin 3 → Lit (Fin n)`. -/
def IsSat3 {n m : ℕ} (φ : Fin m → Fin 3 → Lit (Fin n)) : Prop :=
  ∃ a : Fin n → Bool, ∀ i : Fin m, ∃ r : Fin 3, evalLit a (φ i r) = true

/-- Karp's `3m`-vertex clique graph associated to an `m`-clause 3-CNF formula `φ`. -/
def cliqueGraph {n m : ℕ} (φ : Fin m → Fin 3 → Lit (Fin n)) : SimpleGraph (Fin m × Fin 3) where
  Adj p q := p.1 ≠ q.1 ∧ ¬((φ p.1 p.2).1 = (φ q.1 q.2).1 ∧ (φ p.1 p.2).2 ≠ (φ q.1 q.2).2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun ⟨hv, hp⟩ => h.2 ⟨hv.symm, hp.symm⟩⟩⟩
  loopless := ⟨fun p h => h.1 rfl⟩

theorem main :
    -- Part 1: Wang's 1961 compactness theorem & periodic-vs-torus equivalence
    (∀ (T : Type) [Fintype T] (hM vM : T → T → Prop),
      (∃ f : ℤ × ℤ → T, IsValidPlaneTiling hM vM f) ↔
      (∀ n : ℕ, ∃ f : ℤ × ℤ → T, IsValidBoxTiling hM vM n f)) ∧
    (∀ (T : Type) (hM vM : T → T → Prop) (p q : ℕ), 0 < p → 0 < q →
      ((∃ f : ℤ × ℤ → T, IsValidPlaneTiling hM vM f ∧ IsPeriodicTiling p q f) ↔
       (∃ g : ZMod p × ZMod q → T, IsValidTorusTiling hM vM p q g))) ∧
    -- Part 2: Search-to-decision self-reducibility for CNF-SAT with exact query count n
    (∀ (oracle : ∀ m : ℕ, CNF (Fin m) → Bool),
      (∀ m ψ, oracle m ψ = true ↔ IsSat ψ) →
      ∀ (n : ℕ) (φ : CNF (Fin n)),
        (satWitness n oracle φ).2 = n ∧
        (IsSat φ → evalCNF (satWitness n oracle φ).1 φ = true)) ∧
    -- Part 3: Karp's polynomial-size combinatorial reductions
    (∀ (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      Nonempty (G.Coloring (Fin k)) ↔ IsSat (coloringCNF G k)) ∧
    (∀ (n m : ℕ) (φ : Fin m → Fin 3 → Lit (Fin n)),
      IsSat3 φ ↔
      ∃ S : Finset (Fin m × Fin 3), S.card = m ∧ (cliqueGraph φ).IsClique (S : Set (Fin m × Fin 3))) ∧
    -- Part 4: Chromatic number characterization & clique lower bound
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      ∃ χ : ℕ, χ ≤ n ∧
        (∀ k : ℕ, Nonempty (G.Coloring (Fin k)) ↔ χ ≤ k) ∧
        (∀ S : Finset (Fin n), G.IsClique (S : Set (Fin n)) → S.card ≤ χ)) := by
  sorry

end OMA.S_mo_283780
