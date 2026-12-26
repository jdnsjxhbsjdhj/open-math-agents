import Mathlib

/-!
# The balanced condition for maps from a tree of projective lines to projective space

Source: https://mathoverflow.net/questions/309740
Credit: @Kay0k1

In the notes of Fulton and Pandharipande (Proposition 3) a map f from a genus 0 nodal curve C to
P^r is studied through the pullbacks of the r+1 coordinate hyperplanes. This gives divisors
D_0, ..., D_r on C, away from the nodes, with associated line bundles H_0, ..., H_r. The question is
why one has to consider the balanced condition, that all H_i are isomorphic.

Here C is a tree of projective lines over an algebraically closed field K, with any finite number
of components, and a map C -> P^r is a base point free tuple of r+1 binary forms of a common degree
on every component whose values agree in P^r at each node. Main states that divisors D_i avoiding
the nodes and without a common point come from a map to P^r if and only if they are balanced, that
is D_0, ..., D_r have the same degree on each component (on a tree of projective lines this says
that the line bundles O(D_i) are isomorphic), and that the maps with given divisors form a
principal homogeneous space under the torus (K^*)^(r+1) / K^*.

Scope: this is the statement over a geometric point. Families of curves, the marked points as
sections, stability and the moduli functor are not formalized.
-/

namespace OMA.S_mo_309740

open MvPolynomial

/-- The projective line over K, as the set of lines in the plane. -/
abbrev P1 (K : Type) [Field K] : Type := Projectivization K (Fin 2 → K)

/-- The linear form on the projective line that vanishes exactly at q. -/
noncomputable def lin {K : Type} [Field K] (q : P1 K) : MvPolynomial (Fin 2) K :=
  C (q.rep 0) * X 1 - C (q.rep 1) * X 0

/-- The binary form cutting out the effective divisor D (points with multiplicity). -/
noncomputable def divForm {K : Type} [Field K] (D : Multiset (P1 K)) : MvPolynomial (Fin 2) K :=
  (D.map lin).prod

/-- A nodal curve that is a tree of projective lines. The components are indexed by V, adjacent
components v and w meet in one node, which is the point node v w of the component v and the point
node w v of the component w. Different nodes on one component are different points. -/
structure LineTree (K : Type) [Field K] (V : Type) where
  graph : SimpleGraph V
  isTree : graph.IsTree
  node : V → V → P1 K
  node_inj : ∀ v w w', graph.Adj v w → graph.Adj v w' → node v w = node v w' → w = w'

/-- The tuple F of forms defines a map from the tree of lines to P^r of degree d v on the
component v: the forms on v are homogeneous of degree d v, have no common zero, and the two image
points of every node coincide in P^r. -/
structure IsMap {K : Type} [Field K] {V : Type} {r : ℕ} (T : LineTree K V) (d : V → ℕ)
    (F : V → Fin (r + 1) → MvPolynomial (Fin 2) K) : Prop where
  homog : ∀ v i, (F v i).IsHomogeneous (d v)
  basePointFree : ∀ v (x : Fin 2 → K), x ≠ 0 → ∃ i, eval x (F v i) ≠ 0
  glue : ∀ v w, T.graph.Adj v w →
    ∃ μ : Kˣ, ∀ i, eval (T.node v w).rep (F v i) = μ * eval (T.node w v).rep (F w i)

/-- The pullback of the i-th coordinate hyperplane to the component v is the divisor D v i: the
two binary forms generate the same ideal. -/
def HasDivisors {K : Type} [Field K] {V : Type} {r : ℕ}
    (F : V → Fin (r + 1) → MvPolynomial (Fin 2) K) (D : V → Fin (r + 1) → Multiset (P1 K)) : Prop :=
  ∀ v i, Associated (F v i) (divForm (D v i))

/-- Two tuples of forms define the same map to P^r: they are proportional on every component. -/
def SameMap {K : Type} [Field K] {V : Type} {r : ℕ}
    (F F' : V → Fin (r + 1) → MvPolynomial (Fin 2) K) : Prop :=
  ∀ v, ∃ c : Kˣ, ∀ i, F' v i = C (c : K) * F v i

/-- The action of the diagonal torus of P^r. -/
noncomputable def act {K : Type} [Field K] {V : Type} {r : ℕ} (t : Fin (r + 1) → Kˣ)
    (F : V → Fin (r + 1) → MvPolynomial (Fin 2) K) : V → Fin (r + 1) → MvPolynomial (Fin 2) K :=
  fun v i => C (t i : K) * F v i

theorem main : ∀ (K : Type) [Field K] [IsAlgClosed K] (V : Type) [Finite V] (r : ℕ)
    (T : LineTree K V) (D : V → Fin (r + 1) → Multiset (P1 K)),
    (∀ v w, T.graph.Adj v w → ∀ i, T.node v w ∉ D v i) →
    (∀ v p, ∃ i, p ∉ D v i) →
    ((∃ (d : V → ℕ) (F : V → Fin (r + 1) → MvPolynomial (Fin 2) K),
        IsMap T d F ∧ HasDivisors F D) ↔
      ∀ v i j, (D v i).card = (D v j).card) ∧
    (∀ (d : V → ℕ) (F : V → Fin (r + 1) → MvPolynomial (Fin 2) K),
      IsMap T d F → HasDivisors F D →
      (∀ v i, (D v i).card = d v) ∧
      (∀ t : Fin (r + 1) → Kˣ, IsMap T d (act t F) ∧ HasDivisors (act t F) D) ∧
      (∀ (d' : V → ℕ) (F' : V → Fin (r + 1) → MvPolynomial (Fin 2) K),
        IsMap T d' F' → HasDivisors F' D → ∃ t : Fin (r + 1) → Kˣ, SameMap (act t F) F') ∧
      (∀ t : Fin (r + 1) → Kˣ, SameMap F (act t F) ↔ ∃ s : Kˣ, ∀ i, t i = s)) := by
  sorry

end OMA.S_mo_309740
