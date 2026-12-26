import Mathlib

/-!
# Multiplication-by-`n` on the Abel–Jacobi Image of a Curve

Source: https://mathoverflow.net/questions/381694 (question body and comment
[2] on the image of `X ↪ J(X)` under `[n] : J(X) → J(X)` and the genus-`2`,
`n = 2` sextuple point arising from the `6` Weierstrass points).

Given a curve point set `X`, an abelian group `J` (modeling `J(X) = Div_0 / Div_p`),
a divisor map `div : X → J` (so `AJ p₀ p := div p - div p₀`), and `n : ℕ`:
1. Collision criterion: `n • (div p - div p₀) = n • (div p' - div p₀)` if and
   only if `n • (div p - div p') = 0` (independent of the basepoint `p₀`).
2. Basepoint independence: replacing `p₀` by `p₁` shifts `[n] ∘ AJ` by the
   constant translation `n • (div p₀ - div p₁)`, so injectivity of `[n] ∘ AJ`
   is independent of the basepoint.
3. Genus-`2` Weierstrass collapse (`n = 2`): if `6` distinct points
   `w : Fin 6 → X` satisfy `2 • div (w i) = H` for a common class `H : J`
   (the canonical divisor class), then all `6` points map to the single point
   `H - 2 • div p₀` under `[2] ∘ AJ` (giving a point of multiplicity `≥ 6`).

What is not formalized: smoothness of `X`, the Riemann–Roch theorem, or
ordinary-sextuple-point transversality of tangent branches in `J(X)`.

Credit: @yhay81
-/

namespace OMA.S_mo_381694

theorem main : ∀ (X J : Type) [AddCommGroup J] (div : X → J) (p₀ p₁ : X) (n : ℕ), (∀ p p' : X, n • (div p - div p₀) = n • (div p' - div p₀) ↔ n • (div p - div p') = 0) ∧ (∀ p : X, n • (div p - div p₁) = n • (div p - div p₀) + n • (div p₀ - div p₁)) ∧ (Function.Injective (fun p ↦ n • (div p - div p₀)) ↔ Function.Injective (fun p ↦ n • (div p - div p₁))) ∧ (∀ (H : J) (w : Fin 6 → X), (∀ i : Fin 6, 2 • div (w i) = H) → ∀ i j : Fin 6, 2 • (div (w i) - div p₀) = H - 2 • div p₀ ∧ 2 • (div (w i) - div p₀) = 2 • (div (w j) - div p₀)) := by sorry

end OMA.S_mo_381694
