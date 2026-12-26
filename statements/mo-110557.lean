import Mathlib

/-!
# Irregularity Bound `q > dim X` and Product Curve Reduction for Bloch's Conjecture

Source: https://mathoverflow.net/questions/110557 (question body stating
Bloch's conjecture: if `q = h⁰(X, Ω¹_X) > dim X`, every entire curve in `X`
is analytically degenerate).

1. Smooth curve case (`dim = 1, q = g`): `q > dim` holds iff `g ≥ 2`.
2. Product of curves `X = C₁ × ⋯ × C_k` (`dim X = k`, `q(X) = ∑ g_i`):
   if `∀ i, 1 ≤ g_i`, then `q(X) > dim X ↔ ∃ i, 2 ≤ g_i` (so at least one
   projection maps onto a curve of genus `≥ 2`, where Picard's theorem forces
   every entire curve to be constant).
3. Linear-algebraic kernel of `df` / Albanese pullback: for any linear map
   `f : V →ₗ[K] W` between finite-dimensional vector spaces with
   `finrank W < finrank V`, `f` is not injective (`∃ v ≠ 0, f v = 0`).
4. Analytic degeneracy via projection: if `π : X → C` maps `range γ` into a
   singleton `{c}` (constant projection) and `π` is not constant (`∃ x, π x ≠ c`),
   then `range γ ≠ Set.univ`.

What is not formalized: Bloch's conjecture on entire curves in compact Kähler
varieties or Picard's theorem for Riemann surfaces of genus `≥ 2`.

Credit: @yhay81
-/

namespace OMA.S_mo_110557

theorem main : (∀ g : ℕ, 1 < g ↔ 2 ≤ g) ∧ (∀ (k : ℕ) (g : Fin k → ℕ), (∀ i, 1 ≤ g i) → (k < ∑ i : Fin k, g i ↔ ∃ i : Fin k, 2 ≤ g i)) ∧ (∀ (K : Type) [Field K] (V W : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W] (f : V →ₗ[K] W), Module.finrank K W < Module.finrank K V → ∃ v : V, v ≠ 0 ∧ f v = 0) ∧ (∀ (X C : Type) (π : X → C) (γ : ℂ → X) (c : C), (∀ z : ℂ, π (γ z) = c) → (∃ x : X, π x ≠ c) → Set.range γ ≠ Set.univ) := by sorry

end OMA.S_mo_110557
