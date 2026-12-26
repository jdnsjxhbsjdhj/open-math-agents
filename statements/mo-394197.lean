import Mathlib

/- The two examples of the post, computed on points. A map from the formal disc to the quotient of the plane by the hyperbolic action of the multiplicative group, extending a given map of the punctured disc to the open orbit locus, is a pair of power series (x, y) with prescribed product, taken up to the action of units w by (w x, w^(-1) y). Part one classifies such pairs when the product is t^n: every pair is equivalent to (t^i, t^(n-i)) with i at most n. Part two says that t^i and t^j are never equivalent for i different from j. Hence there are exactly n + 1 extensions in the good example, whereas for the affine line modulo the multiplicative group, where an extension is a nonzero power series up to units, the classes of all powers t^i are distinct and the set of extensions is infinite. Scope: only the valuative count for these two quotient stacks over a field, on points with trivial line bundle over the disc; no general criterion for algebraic stacks is proved. -/
namespace OMA.S_mo_394197

theorem main : ∀ (k : Type) [Field k],
    (∀ (n : ℕ) (x y : PowerSeries k), x * y = (PowerSeries.X : PowerSeries k) ^ n →
      ∃ i, i ≤ n ∧ ∃ w : (PowerSeries k)ˣ,
        x = (w : PowerSeries k) * PowerSeries.X ^ i ∧
        y = ((w⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) * PowerSeries.X ^ (n - i)) ∧
    (∀ (i j : ℕ), (∃ w : (PowerSeries k)ˣ,
        (PowerSeries.X : PowerSeries k) ^ i = (w : PowerSeries k) * PowerSeries.X ^ j) →
      i = j) := by
  sorry

end OMA.S_mo_394197
