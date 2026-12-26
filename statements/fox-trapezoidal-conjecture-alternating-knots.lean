import Mathlib

/-!
# Fox's trapezoidal conjecture for alternating knots

Source: https://arxiv.org/abs/2504.20967
(Ralph H. Fox, Some problems in knot theory, Topology of 3-Manifolds and Related Topics,
Prentice-Hall, 1962; see also https://arxiv.org/abs/2504.20967)
Credit: @TurtlesMaster1

Fox's trapezoidal conjecture (1962) asserts that for every alternating knot `K`, the absolute
values `b_i = |a_i|` of the coefficients of its normalized Alexander polynomial
`Δ_K(t) = ∑_{i=0}^d a_i t^i` (`a_0 ≠ 0`, `a_d ≠ 0`) form a trapezoidal sequence: there exist
`0 ≤ p ≤ q ≤ d` such that `b_0 < ⋯ < b_p = ⋯ = b_q > ⋯ > b_d` (where the strictly increasing
or decreasing parts may be empty, and the plateau may have length 1).

An oriented alternating knot diagram `D` with `n ≥ 1` crossings (including the 1-crossing unknot
diagram) has `2n` directed segments `0, 1, ..., 2n - 1` traversed in cyclic order along the knot,
alternating between over-crossings (at the heads of even segments `o(c)`) and under-crossings
(at the heads of odd segments `u(c)`), with crossing signs `pos(c) ∈ {+1, -1}`. The `4n`
half-edges (darts `Fin (2 * n) × Bool`) carry a vertex rotation `σ` determined by the crossing
signs and an edge-flip involution `α(e, b) = (e, !b)`. Because the 4-regular shadow graph is
connected (`V = n`, `E = 2n`), Euler's formula gives `#faces = n + 2 - 2g ≤ n + 2`, so `D` embeds
on the 2-sphere `S²` (is a planar alternating knot diagram) if and only if the face permutation
`φ = σ ∘ α` admits a surjective invariant map `face : Fin (2 * n) × Bool → Fin (n + 2)`.

In an alternating diagram, the `n` arcs between under-crossings are indexed by `Fin n` (arc `a`
consists of segments `2a` and `2a + 1`). At crossing `c`, the over-arc is `o(c)/2`, incoming
under-arc is `u(c)/2`, and outgoing under-arc is `(u(c)/2 + 1) mod n`. Deleting row `0` and
column `0` of the resulting `n × n` Wirtinger/Alexander matrix over `ℤ[X]` yields a polynomial
`P(X) = ± X^lo Δ_K(X)` whose nonzero coefficient range `[lo, hi]` gives the normalized Alexander
polynomial up to sign.
-/

namespace OMA.S_fox_trapezoidal_conjecture_alternating_knots

open Polynomial

/-- Next directed segment `(e + 1) mod (2n)` along the knot orientation. -/
def nextSeg {n : ℕ} (hn : 1 ≤ n) (e : Fin (2 * n)) : Fin (2 * n) :=
  ⟨(e.val + 1) % (2 * n), Nat.mod_lt _ (Nat.mul_pos (Nat.zero_lt_succ 1) (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))⟩

/-- Planarity condition (Euler characteristic `V - E + F = 2`, i.e. `F = n + 2` faces) for the
combinatorial map of an oriented knot diagram with over-entries `o`, under-entries `u`, and
crossing signs `pos`. The four equations at each crossing `c` encode `face (σ d) = face (α d)`
for the four darts incident to `c`. -/
def IsPlanarDiagram {n : ℕ} (hn : 1 ≤ n) (o u : Fin n → Fin (2 * n))
    (pos : Fin n → Bool) : Prop :=
  ∃ face : Fin (2 * n) × Bool → Fin (n + 2),
    Function.Surjective face ∧
    ∀ c : Fin n,
      let io : Fin (2 * n) × Bool := (o c, true)
      let oo : Fin (2 * n) × Bool := (nextSeg hn (o c), false)
      let iu : Fin (2 * n) × Bool := (u c, true)
      let ou : Fin (2 * n) × Bool := (nextSeg hn (u c), false)
      if pos c then
        face iu = face (o c, false) ∧
        face oo = face (u c, false) ∧
        face ou = face (nextSeg hn (o c), true) ∧
        face io = face (nextSeg hn (u c), true)
      else
        face ou = face (o c, false) ∧
        face io = face (u c, false) ∧
        face iu = face (nextSeg hn (o c), true) ∧
        face oo = face (nextSeg hn (u c), true)

/-- Valid planar alternating knot diagram with `n ≥ 1` crossings: `Sum.elim o u` bijects onto
`Fin (2 * n)` with even over-entries `o` and odd under-entries `u`, and the combinatorial map is
planar (`F = n + 2`). -/
def IsAlternatingDiagram {n : ℕ} (hn : 1 ≤ n) (o u : Fin n → Fin (2 * n))
    (pos : Fin n → Bool) : Prop :=
  Function.Bijective (Sum.elim o u) ∧
  (∀ c : Fin n, Even (o c).val) ∧
  (∀ c : Fin n, Odd (u c).val) ∧
  IsPlanarDiagram hn o u pos

/-- Entry `(c, a)` of the `n × n` Wirtinger/Alexander matrix over `ℤ[X]` for an alternating knot
diagram with `n ≥ 1` crossings. -/
noncomputable def alexanderEntry {n : ℕ} (o u : Fin n → Fin (2 * n))
    (pos : Fin n → Bool) (c a : Fin n) : Polynomial ℤ :=
  let i : ℕ := (o c).val / 2
  let j : ℕ := (u c).val / 2
  let k : ℕ := (j + 1) % n
  (if a.val = i then (1 - X : Polynomial ℤ) else 0) +
  (if pos c then
    (if a.val = j then (X : Polynomial ℤ) else 0) +
    (if a.val = k then (-1 : Polynomial ℤ) else 0)
  else
    (if a.val = j then (-1 : Polynomial ℤ) else 0) +
    (if a.val = k then (X : Polynomial ℤ) else 0))

/-- The `(n - 1) × (n - 1)` Alexander minor (deleting row `0` and column `0`), equal to
`± X^m Δ_K(X)`. -/
noncomputable def alexanderPoly {n : ℕ} (o u : Fin n → Fin (2 * n))
    (pos : Fin n → Bool) : Polynomial ℤ :=
  (Matrix.of fun (r a : Fin (n - 1)) =>
    alexanderEntry o u pos ⟨r.val + 1, by have := r.isLt; omega⟩ ⟨a.val + 1, by have := a.isLt; omega⟩).det

/-- A nonzero polynomial `P ∈ ℤ[X]` has trapezoidal coefficient magnitudes between its lowest and
highest nonzero degrees `lo` and `hi`: strictly increasing on `[lo, p]`, constant on `[p, q]`,
and strictly decreasing on `[q, hi]`. -/
def IsTrapezoidal (P : Polynomial ℤ) : Prop :=
  ∃ lo hi p q : ℕ,
    (∀ i : ℕ, i < lo → P.coeff i = 0) ∧
    (∀ i : ℕ, hi < i → P.coeff i = 0) ∧
    P.coeff lo ≠ 0 ∧
    P.coeff hi ≠ 0 ∧
    lo ≤ p ∧ p ≤ q ∧ q ≤ hi ∧
    (∀ i : ℕ, lo ≤ i → i < p → |P.coeff i| < |P.coeff (i + 1)|) ∧
    (∀ i : ℕ, p ≤ i → i ≤ q → |P.coeff i| = |P.coeff p|) ∧
    (∀ i : ℕ, q ≤ i → i < hi → |P.coeff (i + 1)| < |P.coeff i|)

/-- Fox's trapezoidal conjecture (1962): for every planar alternating knot diagram, the Alexander
polynomial has trapezoidal coefficient magnitudes. -/
theorem main :
    ∀ (n : ℕ) (hn : 1 ≤ n) (o u : Fin n → Fin (2 * n)) (pos : Fin n → Bool),
      IsAlternatingDiagram hn o u pos →
      IsTrapezoidal (alexanderPoly o u pos) := by
  sorry

end OMA.S_fox_trapezoidal_conjecture_alternating_knots
