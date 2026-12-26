import Mathlib

namespace OMA.S_mo_397840

/-!
# Ledrappier Holder cocycles, Busemann functions, and hyperbolic upper half-plane model

Source: https://mathoverflow.net/q/397840 (question body recalls Ledrappier's bijection
between Holder cocycles c : Gamma x dGamma -> R and zero-pressure Holder functions via the
weighted Busemann cocycle, asking whether it extends to finite Gibbs measure or finite volume).

Formalized here are the exact algebraic and geometric cocycle theorems:
(1) exact group-cocycle identities: if c : G x X -> R satisfies the cocycle law
    c(g_1 g_2, xi) = c(g_1, g_2 . xi) + c(g_2, xi), then c(1, xi) = 0 and
    c(g^{-1}, g . xi) = -c(g, xi);
(2) exact Busemann-to-cocycle construction: given any basepoint x_0 in Y, an action of G on
    Y and X, and a G-invariant geometric cocycle beta : X x Y x Y -> R satisfying
    beta(xi, x, z) = beta(xi, x, y) + beta(xi, y, z) and beta(g . xi, g . x, g . y) = beta(xi, x, y),
    setting c(g, xi) = beta(xi, x_0, g^{-1} . x_0) satisfies the exact Ledrappier cocycle law;
(3) exact cohomology / Livsic period invariance: adding a coboundary u(g . xi) - u(xi) yields
    a cocycle with the exact same period at every fixed point g . xi = xi;
(4) concrete Poincare upper half-plane model: beta_infty((x_1, y_1), (x_2, y_2)) = log(y_1 / y_2)
    (for y_1, y_2 > 0) satisfies the cocycle law, vanishes on the diagonal, and is invariant
    under every affine parabolic/hyperbolic isometry (x, y) |-> (a x + b, a y) with a > 0.

Not formalized: Ledrappier's thermodynamic bijection between Holder cocycles and zero-pressure
potentials on compact or finite-Gibbs negatively curved manifolds.

Credit: @yhay81
-/

theorem main : (∀ (G X : Type) [Group G] [MulAction G X] (c : G → X → ℝ), (∀ g₁ g₂ : G, ∀ ξ : X, c (g₁ * g₂) ξ = c g₁ (g₂ • ξ) + c g₂ ξ) → (∀ ξ : X, c 1 ξ = 0) ∧ (∀ (g : G) (ξ : X), c g⁻¹ (g • ξ) = -c g ξ)) ∧ (∀ (G X Y : Type) [Group G] [MulAction G X] [MulAction G Y] (β : X → Y → Y → ℝ) (x₀ : Y), (∀ (ξ : X) (x y z : Y), β ξ x z = β ξ x y + β ξ y z) → (∀ (g : G) (ξ : X) (x y : Y), β (g • ξ) (g • x) (g • y) = β ξ x y) → (let c : G → X → ℝ := fun g ξ => β ξ x₀ (g⁻¹ • x₀); ∀ (g₁ g₂ : G) (ξ : X), c (g₁ * g₂) ξ = c g₁ (g₂ • ξ) + c g₂ ξ)) ∧ (∀ (G X : Type) [Group G] [MulAction G X] (c : G → X → ℝ) (u : X → ℝ), (∀ g₁ g₂ : G, ∀ ξ : X, c (g₁ * g₂) ξ = c g₁ (g₂ • ξ) + c g₂ ξ) → (let c' : G → X → ℝ := fun g ξ => c g ξ + (u (g • ξ) - u ξ); (∀ g₁ g₂ : G, ∀ ξ : X, c' (g₁ * g₂) ξ = c' g₁ (g₂ • ξ) + c' g₂ ξ) ∧ (∀ (g : G) (ξ : X), g • ξ = ξ → c' g ξ = c g ξ))) ∧ (∀ (x₁ x₂ x₃ y₁ y₂ y₃ a b : ℝ), 0 < y₁ → 0 < y₂ → 0 < y₃ → 0 < a → (let β : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun p q => Real.log (p.2 / q.2); β (x₁, y₁) (x₁, y₁) = 0 ∧ β (x₁, y₁) (x₃, y₃) = β (x₁, y₁) (x₂, y₂) + β (x₂, y₂) (x₃, y₃) ∧ β (a * x₁ + b, a * y₁) (a * x₂ + b, a * y₂) = β (x₁, y₁) (x₂, y₂))) := by sorry

end OMA.S_mo_397840
