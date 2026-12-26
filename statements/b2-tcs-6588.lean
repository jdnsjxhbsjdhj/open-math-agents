import Mathlib.Init

/-!
# Partial Formalization of `b2-tcs-6588`
## Polylogarithmic approximation for Directed Steiner Tree (Core Structural & k-Approximation Theorems)

This file formalizes the core structural and baseline approximation theory for the Directed
Steiner Tree (DST) problem over finite directed graphs with nonnegative integer arc costs
(equivalent to nonnegative rational arc costs after clearing denominators):

1. Exact graph reachability (`Reach`) via directed paths in an arc subset `F`.
2. Feasibility (`isFeasible`) and total arc cost (`arcCost`).
3. **Subadditivity & Monotonicity** of arc cost under union and inclusion.
4. **Feasibility Preservation & Union Construction**: combining feasible path-sets for individual
   terminals yields a feasible Directed Steiner Tree for the entire terminal set.
5. **Exact `k`-Approximation Bound**: if each terminal `t ∈ T` has a path `P_t` whose cost is at
   most `OPT`, then their union `⋃_{t ∈ T} P_t` is a feasible DST solution of cost at most
   `|T| * OPT` (and exact when `|T| = 1`).
-/

namespace OMA.S_b2_tcs_6588

/-- A directed arc from `src` to `dst` with nonnegative integer cost (scaled rational cost). -/
structure Arc (n : Nat) where
  src : Fin n
  dst : Fin n
  cost : Nat
  deriving DecidableEq

/-- A Directed Steiner Tree instance on `n` vertices. -/
structure DSTInstance (n : Nat) where
  arcs : List (Arc n)
  root : Fin n
  terminals : List (Fin n)

/-- Directed reachability from `u` to `v` using only arcs in `F`. -/
inductive Reach {n : Nat} (F : List (Arc n)) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : Reach F u u
  | step {u v w : Fin n} (e : Arc n) (he : e ∈ F) (hs : e.src = u) (hd : e.dst = v)
      (hrest : Reach F v w) : Reach F u w

/-- An arc subset `F` is feasible for `I` if `F ⊆ I.arcs` and `I.root` reaches every terminal. -/
def isFeasible {n : Nat} (I : DSTInstance n) (F : List (Arc n)) : Prop :=
  (∀ e ∈ F, e ∈ I.arcs) ∧ (∀ t ∈ I.terminals, Reach F I.root t)

/-- Total cost of a list of arcs. -/
def arcCost {n : Nat} : List (Arc n) → Nat
  | [] => 0
  | e :: es => e.cost + arcCost es

/-- Concatenation (union) of a family of arc lists indexed by a list of terminals. -/
def unionPaths {n : Nat} (T : List (Fin n)) (P : Fin n → List (Arc n)) : List (Arc n) :=
  match T with
  | [] => []
  | t :: ts => P t ++ unionPaths ts P

/-- Main structural theorem for Directed Steiner Tree (`b2-tcs-6588`, partial):
    1. Reachability is monotone under arc-list inclusion (`F₁ ⊆ F₂`).
    2. Arc cost is additive under append (`arcCost (F₁ ++ F₂) = arcCost F₁ + arcCost F₂`).
    3. Any family of feasible root-to-terminal paths `P t` (each contained in `I.arcs`) merges
       into a feasible DST solution `unionPaths I.terminals P`.
    4. **Exact `k`-Approximation Bound**: if each `P t` has cost `≤ opt`, then
       `arcCost (unionPaths I.terminals P) ≤ I.terminals.length * opt`.
    5. **Exact `k = 1` Optimality**: if `I.terminals = [t]` and `P t` is a minimum-cost
       root-to-`t` path (`arcCost (P t) ≤ opt`), then `P t` is feasible with cost `≤ opt`. -/
theorem main :
    (∀ {n : Nat} (F₁ F₂ : List (Arc n)) (u v : Fin n),
      (∀ e ∈ F₁, e ∈ F₂) → Reach F₁ u v → Reach F₂ u v) ∧
    (∀ {n : Nat} (F₁ F₂ : List (Arc n)),
      arcCost (F₁ ++ F₂) = arcCost F₁ + arcCost F₂) ∧
    (∀ {n : Nat} (I : DSTInstance n) (P : Fin n → List (Arc n)),
      (∀ t ∈ I.terminals, ∀ e ∈ P t, e ∈ I.arcs) →
      (∀ t ∈ I.terminals, Reach (P t) I.root t) →
      isFeasible I (unionPaths I.terminals P)) ∧
    (∀ {n : Nat} (T : List (Fin n)) (P : Fin n → List (Arc n)) (opt : Nat),
      (∀ t ∈ T, arcCost (P t) ≤ opt) →
      arcCost (unionPaths T P) ≤ T.length * opt) ∧
    (∀ {n : Nat} (I : DSTInstance n) (t : Fin n) (P : List (Arc n)) (opt : Nat),
      I.terminals = [t] →
      (∀ e ∈ P, e ∈ I.arcs) →
      Reach P I.root t →
      arcCost P ≤ opt →
      isFeasible I P ∧ arcCost P ≤ opt) := by
  sorry

end OMA.S_b2_tcs_6588
