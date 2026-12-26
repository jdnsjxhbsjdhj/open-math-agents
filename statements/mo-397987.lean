import Mathlib

/-!
# Fibers of a Period Map: Injectivity (Torelli) vs Jumping Fiber Dimensions

Source: https://mathoverflow.net/questions/397987 (question body asking whether,
when the Torelli theorem fails and fibers of a period map have positive
dimension, fibers over different points can have different dimensions).

This statement formalizes the exact contrast between linear and algebraic maps:
1. **Torelli / injectivity equivalence:** for any function `p : α → β`,
   `Function.Injective p` holds iff every nonempty fiber `p ⁻¹' {b}` is a
   subsingleton (`∀ b x y, p x = b → p y = b → x = y`).
2. **Linear period maps have constant fiber dimension:** for any field `K`,
   `K`-linear map `L : V →ₗ[K] W`, and `b ∈ LinearMap.range L`, the fiber
   `{x : V | L x = b}` is an exact affine translate of `LinearMap.ker L`
   (in bijection with `LinearMap.ker L` via `v ↦ x₀ + v`).
3. **Algebraic jumping-fiber phenomenon (explicit witness):** for the blow-down
   map `β : ℂ × ℂ → ℂ × ℂ`, `β (x, y) := (x, x * y)`, the fiber over `(0, 0)`
   is an entire complex line `{(0, y) | y : ℂ}` (in bijection with `ℂ`, hence
   infinite), whereas the fiber over `(1, 0)` is the singleton `{(1, 0)}` (of
   cardinality `1`)!

What is not formalized: non-Torelli period maps of smooth projective varieties
or intermediate Jacobians.

Credit: @yhay81
-/

namespace OMA.S_mo_397987

theorem main : (∀ (α β : Type) (p : α → β), Function.Injective p ↔ ∀ (b : β) (x y : α), p x = b → p y = b → x = y) ∧ (∀ (K V W : Type) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (L : V →ₗ[K] W) (b : W), b ∈ LinearMap.range L → Nonempty (LinearMap.ker L ≃ {x : V // L x = b})) ∧ (let β : ℂ × ℂ → ℂ × ℂ := fun p ↦ (p.1, p.1 * p.2); Nonempty (ℂ ≃ {p : ℂ × ℂ // β p = (0, 0)}) ∧ {p : ℂ × ℂ | β p = (0, 0)}.Infinite ∧ Nat.card {p : ℂ × ℂ // β p = (1, 0)} = 1) := by sorry

end OMA.S_mo_397987
