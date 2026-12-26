import Mathlib

/-!
# Polyhedral Structure of the DFJ TSP Formulation: Subtour Elimination vs. Integrality Cuts

Source: https://mathoverflow.net/questions/501687
- Question & answer: Investigates the computational and structural roles of the two main constraint
  families in Concorde's exact Dantzig–Fulkerson–Johnson (DFJ) branch-and-cut solver for the
  symmetric Traveling Salesman Problem: subtour elimination constraints (SECs) and integrality
  (blossom / 2-matching / comb) cutting planes.

Conventions & Scope:
- Symmetric TSP LP points are represented as symmetric zero-diagonal edge-weight matrices
  `x : Fin n → Fin n → ℚ` (`IsSymmZero x`) in the box `[0, 1]` (`InBox x`).
- Degree constraints (`SatisfiesDegree x`, defining the 2-factor relaxation `DEG(n)`):
  `∀ i, ∑ j, x i j = 2`.
- DFJ Subtour Elimination Constraints (`SEP(n)`):
  - Cut form (`SatisfiesSEC_cut x`): `∀ S, S.Nonempty → S ≠ Finset.univ → 2 ≤ cutVal x S`.
  - Internal-edge form (`SatisfiesSEC_int x`):
    `∀ S, S.Nonempty → S ≠ Finset.univ → internalSum x S ≤ 2 * (S.card - 1 : ℚ)`
    (where `internalSum x S = ∑ i ∈ S, ∑ j ∈ S, x i j = 2 * ∑_{e ⊆ S} x_e`).
- Part 1 (DFJ Cut–Internal Conservation, Equivalence, Redundancy, and Exponential Count):
  1. For every `x` satisfying `IsSymmZero x` and `SatisfiesDegree x`:
     - Total edge sum `∑ i, ∑ j, x i j = 2 * n`.
     - Conservation identity: `cutVal x S + internalSum x S = 2 * S.card`.
     - Exact equivalence: `SatisfiesSEC_cut x ↔ SatisfiesSEC_int x`.
     - Cut symmetry: `cutVal x Sᶜ = cutVal x S`, and automatic satisfaction `cutVal x S = 2` for
       `|S| = 1` or `|S| = n - 1`.
  2. For every `n ≥ 3`, the number of nontrivial DFJ subtour cuts (`2 ≤ |S| ≤ n - 2`) equals
     `2 ^ n - 2 - 2 * n`.
- Part 2 (Hamiltonian Tours vs. Integral 2-Factors — Necessity of Subtour Elimination):
  1. For every `n ≥ 3` and every single-cycle permutation `σ : Equiv.Perm (Fin n)` (transitive on
     `Fin n`), its tour incidence vector `tourVec σ` satisfies `IsSymmZero`, `InBox`, `IsIntegral`,
     `SatisfiesDegree`, and all `2 ^ n - 2` DFJ subtour elimination constraints `SatisfiesSEC_cut`.
  2. For every `n ≥ 6`, there exists an integral 2-factor (`IsSymmZero`, `InBox`, `IsIntegral`,
     `SatisfiesDegree`) that violates `SatisfiesSEC_cut` (having a cut of weight `0`).
- Part 3 (Edmonds 2-Matching / Blossom Integrality Cutting Planes):
  For any handle `H : Finset (Fin n)` and any odd number `2 * m + 1` of pairwise-disjoint tooth
  edges `{(u t, v t)}` crossing `(H, Hᶜ)` (`u t ∈ H`, `v t ∉ H`, `u` injective), every integral
  2-factor (`IsSymmZero`, `InBox`, `IsIntegral`, `SatisfiesDegree`) satisfies the Chvátal–Gomory
  rounded blossom inequality:
    `internalSum x H / 2 + ∑ t : Fin (2 * m + 1), x (u t) (v t) ≤ (H.card : ℚ) + (m : ℚ)`.
- Part 4 (Strict Integrality Gap `TSP(n) ⊊ SEP(n)` for all `n ≥ 6` — Necessity of Integrality Cuts):
  For every `n ≥ 6`, there exists a fractional point `x*` (the subdivided half-integral 3-prism)
  satisfying `IsSymmZero`, `InBox`, `SatisfiesDegree`, and ALL `2 ^ n - 2` DFJ subtour elimination
  constraints `SatisfiesSEC_cut`, yet strictly violating an Edmonds 3-tooth blossom inequality
  (`9 / 2 > 4`), proving `x*` cannot be integral (nor in the convex hull of integral 2-factors).
- Not formalized: empirical runtime profiling of the Concorde C codebase on TSPLIB benchmarks.
-/

namespace OMA.S_mo_501687

/-- Symmetry and zero diagonal for undirected edge weights on `K_n`. -/
def IsSymmZero {n : ℕ} (x : Fin n → Fin n → ℚ) : Prop :=
  (∀ i j : Fin n, x i j = x j i) ∧ (∀ i : Fin n, x i i = 0)

/-- Box bounds `0 ≤ x i j ≤ 1`. -/
def InBox {n : ℕ} (x : Fin n → Fin n → ℚ) : Prop :=
  ∀ i j : Fin n, 0 ≤ x i j ∧ x i j ≤ 1

/-- Integrality `x i j ∈ {0, 1}`. -/
def IsIntegral {n : ℕ} (x : Fin n → Fin n → ℚ) : Prop :=
  ∀ i j : Fin n, x i j = 0 ∨ x i j = 1

/-- Degree-2 constraints `∑_j x i j = 2` for every vertex `i`. -/
def SatisfiesDegree {n : ℕ} (x : Fin n → Fin n → ℚ) : Prop :=
  ∀ i : Fin n, ∑ j : Fin n, x i j = 2

/-- Cut weight `x(δ(S)) = ∑_{i ∈ S} ∑_{j ∈ Sᶜ} x i j`. -/
def cutVal {n : ℕ} (x : Fin n → Fin n → ℚ) (S : Finset (Fin n)) : ℚ :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j

/-- Twice the internal edge weight `2 x(E(S)) = ∑_{i ∈ S} ∑_{j ∈ S} x i j`. -/
def internalSum {n : ℕ} (x : Fin n → Fin n → ℚ) (S : Finset (Fin n)) : ℚ :=
  ∑ i ∈ S, ∑ j ∈ S, x i j

/-- DFJ subtour elimination constraints in cut form: `x(δ(S)) ≥ 2` for all nonempty proper `S`. -/
def SatisfiesSEC_cut {n : ℕ} (x : Fin n → Fin n → ℚ) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 2 ≤ cutVal x S

/-- DFJ subtour elimination constraints in internal-edge form: `2 x(E(S)) ≤ 2(|S| - 1)`. -/
def SatisfiesSEC_int {n : ℕ} (x : Fin n → Fin n → ℚ) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    internalSum x S ≤ 2 * ((S.card : ℚ) - 1)

/-- Undirected incidence vector of a permutation `σ : Equiv.Perm (Fin n)`. -/
def tourVec {n : ℕ} (σ : Equiv.Perm (Fin n)) : Fin n → Fin n → ℚ :=
  fun i j => if σ i = j ∨ σ j = i then 1 else 0

/-- A permutation `σ` is a single cycle (transitive on `Fin n`). -/
def IsSingleCycle {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b : Fin n, ∃ k : ℕ, (σ ^ k) a = b

/-- Main theorem for MO 501687:
1. DFJ cut-internal conservation, cut/internal SEC equivalence, cut symmetry, singleton/co-singleton
   redundancy, and exact exponential count `2^n - 2 - 2n` of nontrivial SECs for `n ≥ 3`.
2. Every single-cycle Hamiltonian tour (`n ≥ 3`) satisfies all DFJ SECs, while for every `n ≥ 6`
   there is an integral 2-factor violating `SatisfiesSEC_cut`.
3. General Edmonds 2-matching / blossom cutting-plane validity for all integral 2-factors.
4. For every `n ≥ 6`, an explicit fractional point in `SEP(n)` (satisfying degree, box, and ALL
   `2^n - 2` DFJ SECs) that strictly violates a 3-tooth Edmonds blossom inequality (`9/2 > 4`). -/
theorem main :
    -- Part 1: DFJ cut/internal equivalence, redundancy, and exponential SEC count
    ((∀ (n : ℕ) (x : Fin n → Fin n → ℚ), IsSymmZero x → SatisfiesDegree x →
        (∑ i : Fin n, ∑ j : Fin n, x i j = 2 * (n : ℚ)) ∧
        (∀ S : Finset (Fin n), cutVal x S + internalSum x S = 2 * (S.card : ℚ)) ∧
        (SatisfiesSEC_cut x ↔ SatisfiesSEC_int x) ∧
        (∀ S : Finset (Fin n), cutVal x Sᶜ = cutVal x S) ∧
        (∀ S : Finset (Fin n), (S.card = 1 ∨ S.card + 1 = n) → cutVal x S = 2)) ∧
     (∀ n : ℕ, 3 ≤ n →
        (Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card ∧ S.card + 2 ≤ n)).card =
          2 ^ n - 2 - 2 * n)) ∧
    -- Part 2: Hamiltonian tours satisfy all SECs, while DEG(n) ⊄ SEP(n) for n ≥ 6
    ((∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), 3 ≤ n → IsSingleCycle σ →
        IsSymmZero (tourVec σ) ∧ InBox (tourVec σ) ∧ IsIntegral (tourVec σ) ∧
        SatisfiesDegree (tourVec σ) ∧ SatisfiesSEC_cut (tourVec σ)) ∧
     (∀ n : ℕ, 6 ≤ n →
        ∃ x : Fin n → Fin n → ℚ,
          IsSymmZero x ∧ InBox x ∧ IsIntegral x ∧ SatisfiesDegree x ∧ ¬ SatisfiesSEC_cut x)) ∧
    -- Part 3: General Edmonds 2-matching / blossom integrality inequality
    (∀ (n m : ℕ) (x : Fin n → Fin n → ℚ) (H : Finset (Fin n))
      (u v : Fin (2 * m + 1) → Fin n),
      IsSymmZero x → InBox x → IsIntegral x → SatisfiesDegree x →
      Function.Injective u →
      (∀ t, u t ∈ H) → (∀ t, v t ∉ H) →
      internalSum x H / 2 + ∑ t : Fin (2 * m + 1), x (u t) (v t) ≤ (H.card : ℚ) + (m : ℚ)) ∧
    -- Part 4: Strict integrality gap SEP(n) ⊋ TSP(n) via blossom violation for all n ≥ 6
    (∀ n : ℕ, 6 ≤ n →
      ∃ (x : Fin n → Fin n → ℚ) (H : Finset (Fin n)) (u v : Fin 3 → Fin n),
        IsSymmZero x ∧ InBox x ∧ SatisfiesDegree x ∧ SatisfiesSEC_cut x ∧
        Function.Injective u ∧ (∀ t, u t ∈ H) ∧ (∀ t, v t ∉ H) ∧
        (H.card : ℚ) + 1 < internalSum x H / 2 + ∑ t : Fin 3, x (u t) (v t)) := by
  sorry

end OMA.S_mo_501687
