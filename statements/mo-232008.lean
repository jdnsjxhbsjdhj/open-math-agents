import Mathlib

/-!
# Complex Structure Moduli Count of a Generic Weierstrass CY3 over `ℂℙ²`

Source: https://mathoverflow.net/questions/232008 (question body computing
the complex structure moduli of a generic elliptically fibered Calabi–Yau
threefold `y² = x³ + f x z⁴ + g z⁶` over `ℂℙ²`, where `f, g` are homogeneous
polynomials of degrees `12, 18` in `3` variables, giving
`C(12+3-1, 12) = 91`, `C(18+3-1, 18) = 190`, `dim GL(3, ℂ) = 9`, and
`91 + 190 - 9 = 272`, plus the specialized form `f = f₃ f₉ + f₆²`).

This statement formalizes:
1. **Stars-and-bars monomial count:** for all `n d : ℕ` with `1 ≤ n`, the
   number of multi-indices `a : Fin n → ℕ` with `∑ i : Fin n, a i = d` equals
   `Nat.choose (d + n - 1) d` (the exact count of degree-`d` homogeneous
   monomials in `n` variables).
2. **Generic CY3 count over `ℂℙ²`:** `Nat.choose (12 + 3 - 1) 12 = 91`,
   `Nat.choose (18 + 3 - 1) 18 = 190`, `3 * 3 = 9`, and `91 + 190 - 9 = 272`.
3. **Specialized `f = f₃ f₉ + f₆²` counts:** `Nat.choose (3 + 3 - 1) 3 = 10`,
   `Nat.choose (6 + 3 - 1) 6 = 28`, `Nat.choose (9 + 3 - 1) 9 = 55`,
   `10 + 28 + 55 = 93`, and subtracting the `1`-dimensional scaling redundancy
   `(f₃, f₉) ↦ (λ f₃, λ⁻¹ f₉)` gives `92` (with degree checks `3 + 9 = 12` and
   `2 * 6 = 12`).

What is not formalized: Jacobian smoothness of the CY3 hypersurface, the
Hodge number `h^{2,1}`, or the codimension of the locus `f = f₃ f₉ + f₆²`.

Credit: @yhay81
-/

namespace OMA.S_mo_232008

theorem main : (∀ (n d : ℕ), 1 ≤ n → Nat.card {a : Fin n → ℕ // ∑ i : Fin n, a i = d} = Nat.choose (d + n - 1) d) ∧ (Nat.choose (12 + 3 - 1) 12 = 91 ∧ Nat.choose (18 + 3 - 1) 18 = 190 ∧ 3 * 3 = 9 ∧ 91 + 190 - 9 = 272) ∧ (Nat.choose (3 + 3 - 1) 3 = 10 ∧ Nat.choose (6 + 3 - 1) 6 = 28 ∧ Nat.choose (9 + 3 - 1) 9 = 55 ∧ 10 + 28 + 55 = 93 ∧ 93 - 1 = 92) := by sorry

end OMA.S_mo_232008
