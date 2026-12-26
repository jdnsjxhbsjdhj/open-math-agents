import Mathlib

/-!
# The motivic Riemann hypothesis for Tate motives: the dual is the inverse

Source: https://mathoverflow.net/questions/364230

The post proposes a Riemann hypothesis for the motivic zeta function Z_mot(M, t) = sum of [Sym^n M] t^n: every
root α in K_0(Mot_k) of the numerator or denominator should satisfy α ⊗ α^∨ = L^i for an appropriate i, by
analogy with the Weil conjectures and compatibly with point counting. It asks whether there is an obvious
reason why this would not hold.

`main` works in the K-ring of pure Tate motives, the Laurent polynomial ring over ℤ in the class L = `T 1` of
the Lefschetz motive, with dual `T n ↦ T (-n)` and Sym^n (L^a) = L^(a n).
1. Z_mot(L^a, t) = 1 / (1 - L^a t).
2. The only root of the denominator is α = L^(-a).
3. For every power of L the product with the dual is 1, and 1 = L^i only for i = 0.
4, 5. Under point counting (L ↦ q) the product α ⊗ α^∨ goes to 1, while the square of the absolute value of
the image of L^b is the image of L^i exactly for i = 2 b.
6. In ℤ × ℤ (which contains the rational representation ring of the cyclic group of order 3 as pairs: value
at 1, value at a generator) the polynomial t^2 - ρ t + 1 with ρ = (2, -1) has no root.
-/

namespace OMA.S_mo_364230

open LaurentPolynomial

/-- The K-ring of pure Tate motives. `T n` is the class of the n-th tensor power of the Lefschetz motive. -/
abbrev KTate : Type := LaurentPolynomial ℤ

/-- The dual of a motive, on the K-ring: it sends `T n` to `T (-n)`. -/
noncomputable def dual : KTate ≃ₐ[ℤ] KTate := LaurentPolynomial.invert

/-- The motivic zeta function of the a-th power of the Lefschetz motive: Sym^n (L^a) = L^(a n). -/
noncomputable def Zmot (a : ℤ) : PowerSeries KTate := PowerSeries.mk fun n : ℕ => (T (a * n) : KTate)

/-- Point counting over a field with q elements: the ring homomorphism with L ↦ q. -/
noncomputable def count (q : ℚˣ) : KTate →+* ℚ := LaurentPolynomial.eval₂ (Int.castRingHom ℚ) q

theorem main :
    -- 1. rationality
    (∀ a : ℤ, (1 - PowerSeries.C (T a : KTate) * PowerSeries.X) * Zmot a = 1) ∧
    -- 2. the only root of the denominator
    (∀ (a : ℤ) (α : KTate), 1 - T a * α = 0 ↔ α = T (-a)) ∧
    -- 3. the product with the dual is the unit, which is a power of L only for the exponent 0
    (∀ b i : ℤ, (T b : KTate) * dual (T b) = T i ↔ i = 0) ∧
    -- 4. point counting sends the product with the dual to 1
    (∀ (q : ℚˣ) (b : ℤ), count q (T b * dual (T b)) = 1) ∧
    -- 5. the exponent of the Weil conjectures
    (∀ q : ℚˣ, 1 < (q : ℚ) → ∀ b i : ℤ, count q (T b) * count q (T b) = count q (T i) ↔ i = 2 * b) ∧
    -- 6. a denominator without roots
    (¬ ∃ α : ℤ × ℤ, α ^ 2 - (2, -1) * α + 1 = 0) := by
  sorry

end OMA.S_mo_364230
