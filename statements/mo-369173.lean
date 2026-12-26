import Mathlib

/-!
# The two families of number fields of the curve y^2 - x^3 + x + 1 = 0 over the rationals

Source: https://mathoverflow.net/questions/369173

The post takes a polynomial f(x, y) over a number field k, its own example being f = y^2 - x^3 + x + 1, puts values of k
for one variable, adjoins the roots of the resulting polynomial in the other variable, and asks how the fields and the
Galois groups of their normal closures vary in such a family, and where to learn the theory. This file treats the example
of the post over the rational numbers, for both families.

`cubic t` is f(x, t) up to sign, a polynomial in x, and `quadratic t` is f(t, y), a polynomial in y. `main` states that
for every rational t whose denominator is not divisible by 3, in particular for every integer t:
1. `cubic t` is irreducible, it has at most one real root and three complex roots, and its Galois group has order 6,
   so it is the full symmetric group on the three roots;
2. `quadratic t` is irreducible.
-/

namespace OMA.S_mo_369173

open Polynomial

/-- The polynomial `x^3 - x - (1 + t^2)`, that is `-f(x, t)` for `f = y^2 - x^3 + x + 1`. -/
noncomputable def cubic (t : ℚ) : ℚ[X] := X ^ 3 - X - C (1 + t ^ 2)

/-- The polynomial `y^2 - (t^3 - t - 1)`, that is `f(t, y)` for `f = y^2 - x^3 + x + 1`. -/
noncomputable def quadratic (t : ℚ) : ℚ[X] := X ^ 2 - C (t ^ 3 - t - 1)

theorem main : ∀ t : ℚ, ¬ 3 ∣ t.den →
    Irreducible (cubic t) ∧
    (∀ x y : ℝ, x ∈ (cubic t).rootSet ℝ → y ∈ (cubic t).rootSet ℝ → x = y) ∧
    Fintype.card ((cubic t).rootSet ℂ) = 3 ∧
    Nat.card (cubic t).Gal = 6 ∧
    Irreducible (quadratic t) := by
  sorry

end OMA.S_mo_369173
