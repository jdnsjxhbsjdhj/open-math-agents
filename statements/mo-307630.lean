import Mathlib

/-!
# Blow-Up Intersection Algebra and the `(-1)`-Curve Relation `σ₁² = -c₁(B) · σ₁ + e`

Source: https://mathoverflow.net/questions/307630 (question body computing
divisor intersections after blowing up the base `B` of an elliptically fibered
threefold at a smooth point where a section `σ₁` wraps a `(-1)`-curve `e`,
with `σ₁² = -c₁(B) · σ₁ + e`).

This statement formalizes the exact Chow-ring / bilinear-intersection
identities of a point blow-up `π : B̃ → B` with exceptional divisor `E`
(`E² = -1`, `π* D · E = 0`, `π* D₁ · π* D₂ = D₁ · D₂`, and canonical class
`K_{B̃} = π* K_B + E`, i.e., `c₁(B̃) = π* c₁(B) - E`):
1. **Orthogonal pullback decomposition:** for any commutative ring `R` and
   symmetric bilinear pairing `I : V →ₗ[R] V →ₗ[R] R` with `π* D` orthogonal
   to `E` (`I (p D) E = 0`), `I E E = -1`, and `I (p D₁) (p D₂) = I₀ D₁ D₂`,
   the strict transform `D̃ := p D - m • E` satisfies
   `I D̃ D̃ = I₀ D D - m ^ 2` and `I D̃ E = m` (so a smooth curve of multiplicity
   `1` drops self-intersection by `1`: `I D̃ D̃ = I₀ D D - 1`).
2. **Adjunction for a `(-1)`-curve:** if `I K E = -1` and `I E E = -1`, then
   `I (K + E) E = -2` (matching arithmetic genus `p_a(E) = 0`:
   `2 p_a(E) - 2 = (K + E) · E = -2`).
3. **Section self-intersection relation:** if `s * s = -c * s + e` in a
   commutative ring `R`, then `s * s + c * s = e` and for every `d : R`,
   `d * (s * s) = -d * c * s + d * e` (reducing degree-`2` powers of `σ₁` to
   linear expressions in `σ₁` and the codimension-`2` cycle `e`).

What is not formalized: non-Weierstrass elliptically fibered threefolds,
Mordell–Weil groups of threefolds, or fiber products `X ×_B σ₁`.

Credit: @yhay81
-/

namespace OMA.S_mo_307630

theorem main : (∀ (R V V₀ : Type) [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup V₀] [Module R V₀] (I : V →ₗ[R] V →ₗ[R] R) (I₀ : V₀ →ₗ[R] V₀ →ₗ[R] R) (p : V₀ →ₗ[R] V) (E : V), (∀ x y : V, I x y = I y x) → (∀ D : V₀, I (p D) E = 0) → I E E = -1 → (∀ D₁ D₂ : V₀, I (p D₁) (p D₂) = I₀ D₁ D₂) → ∀ (D : V₀) (m : R), I (p D - m • E) (p D - m • E) = I₀ D D - m ^ 2 ∧ I (p D - m • E) E = m ∧ (I (p D - E) (p D - E) = I₀ D D - 1)) ∧ (∀ (R V : Type) [CommRing R] [AddCommGroup V] [Module R V] (I : V →ₗ[R] V →ₗ[R] R) (K E : V), I K E = -1 → I E E = -1 → I (K + E) E = -2) ∧ (∀ (R : Type) [CommRing R] (s c e d : R), s * s = -c * s + e → s * s + c * s = e ∧ d * (s * s) = -d * c * s + d * e) := by sorry

end OMA.S_mo_307630
