import Mathlib

/-!
# The Coleman Logarithmic Derivative Operator `D f = (1 + T) f'(T) / f(T)`

Source: https://mathoverflow.net/questions/423555 (question body recalling
that logarithmic derivatives of Coleman power series of cyclotomic and elliptic
units recover special values of `ζ` and Hecke `L`-functions).

For any commutative ring `R` and formal power series `f : PowerSeries R` (or
polynomial / differentiable function `f : ℂ → ℂ`), define the logarithmic
derivative weight operator `(1 + X) * f'(X)`. This statement formalizes:
1. **Derivation / multiplicative-to-additive law:** for differentiable
   functions `f g : ℂ → ℂ` with `f z ≠ 0`, `g z ≠ 0`, the operator
   `L(f, df, z) := (1 + z) * df / f z` satisfies
   `L(f * g) = L(f) + L(g)`, `L(1) = 0`, and `L(f ^ n) = n * L(f)`.
2. **Evaluation at `T = ζ - 1`:** for `f(T) = (1 + T) ^ a - 1` (`a : ℕ`,
   `1 ≤ a`), its derivative satisfies `(1 + T) * f'(T) = a * (1 + T) ^ a = a * (f(T) + 1)`
   for all `T : ℂ`; and if `ζ : ℂ` satisfies `ζ ^ a ≠ 1`, then at `T = ζ - 1`
   the Coleman logarithmic derivative equals `a * ζ ^ a / (ζ ^ a - 1)`.
3. **Formal `PowerSeries` logarithmic derivative identity:** for any
   `f g : PowerSeries R` over a commutative ring `R`, letting
   `δ h := (1 + PowerSeries.X) * PowerSeries.derivative R h`, we have
   `δ (f * g) = δ f * g + f * δ g` and `δ (1) = 0`.

What is not formalized: Coleman's norm-compatible power series theorem,
`p`-adic measures, Coates–Wiles homomorphisms, or `L(E, χ, 1)`.

Credit: @yhay81
-/

namespace OMA.S_mo_423555

theorem main : (∀ (f g : ℂ → ℂ) (df dg z : ℂ), HasDerivAt f df z → HasDerivAt g dg z → f z ≠ 0 → g z ≠ 0 → (1 + z) * (df * g z + f z * dg) / (f z * g z) = (1 + z) * df / f z + (1 + z) * dg / g z ∧ (∀ n : ℕ, HasDerivAt (fun w ↦ f w ^ n) ((n : ℂ) * f z ^ (n - 1) * df) z ∧ (1 + z) * ((n : ℂ) * f z ^ (n - 1) * df) / f z ^ n = (n : ℂ) * ((1 + z) * df / f z))) ∧ (∀ (a : ℕ), 1 ≤ a → ∀ T : ℂ, HasDerivAt (fun w : ℂ ↦ (1 + w) ^ a - 1) ((a : ℂ) * (1 + T) ^ (a - 1)) T ∧ (1 + T) * ((a : ℂ) * (1 + T) ^ (a - 1)) = (a : ℂ) * (((1 + T) ^ a - 1) + 1) ∧ (∀ ζ : ℂ, ζ ^ a ≠ 1 → (1 + (ζ - 1)) * ((a : ℂ) * (1 + (ζ - 1)) ^ (a - 1)) / ((1 + (ζ - 1)) ^ a - 1) = (a : ℂ) * ζ ^ a / (ζ ^ a - 1))) ∧ (∀ (R : Type) [CommRing R] (f g : PowerSeries R), (1 + PowerSeries.X) * PowerSeries.derivative R (f * g) = (1 + PowerSeries.X) * PowerSeries.derivative R f * g + f * ((1 + PowerSeries.X) * PowerSeries.derivative R g) ∧ (1 + PowerSeries.X) * PowerSeries.derivative R (1 : PowerSeries R) = 0) := by sorry

end OMA.S_mo_423555
