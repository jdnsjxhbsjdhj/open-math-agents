import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Lattice.Nat

/-!
# Domination number of the queen graph on the 23 × 23 torus

Source: https://lefttosolve.com/p/toroidal-queen-domination-number
Reference: https://oeis.org/A279402

For a positive integer `n`, the toroidal queen graph `Q_n^{tor}` has vertex set
`(ℤ / nℤ)²`, with two distinct vertices `(x₁, y₁)` and `(x₂, y₂)` adjacent when they
lie in the same row (`x₁ = x₂`), column (`y₁ = y₂`), or toroidal diagonal
(`x₁ - y₁ = x₂ - y₂` or `x₁ + y₁ = x₂ + y₂`). The domination number `γ(Q_n^{tor})`
is the minimum cardinality of a subset `D ⊆ (ℤ / nℤ)²` such that every vertex lies
in `D` or is adjacent to a vertex in `D`.

The statement asserts that `γ(Q_{23}^{tor}) = 12`.

Formalization notes:
* `Attacks n q p` holds when `q = p` or `q` and `p` are adjacent in `Q_n^{tor}`.
* `IsDominating n D` therefore states precisely that every vertex lies in `D` or is
  adjacent to a vertex of `D`.
* `gamma n` is the `sInf` of cardinalities of dominating sets in `Q_n^{tor}`.
-/

namespace OMA.S_toroidal_queen_domination_number

/-- Two squares on the `n × n` torus lie on the same queen line (row, column, or either
toroidal diagonal). -/
def Attacks (n : ℕ) (p q : ZMod n × ZMod n) : Prop :=
  p.1 = q.1 ∨ p.2 = q.2 ∨ p.1 - p.2 = q.1 - q.2 ∨ p.1 + p.2 = q.1 + q.2

/-- A finite set of squares dominates the `n × n` toroidal queen graph if every square is
equal to or adjacent to some square in `D`. -/
def IsDominating (n : ℕ) (D : Finset (ZMod n × ZMod n)) : Prop :=
  ∀ p : ZMod n × ZMod n, ∃ q ∈ D, Attacks n q p

/-- The domination number `γ(Q_n^{tor})`, the minimum size of a dominating set on the
`n × n` toroidal queen graph. -/
noncomputable def gamma (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ D : Finset (ZMod n × ZMod n), D.card = k ∧ IsDominating n D}

/-- The domination number of the queen graph on the `23 × 23` torus is `12`. -/
theorem main : gamma 23 = 12 := by
  sorry

end OMA.S_toroidal_queen_domination_number
