import Mathlib

/-!
# The Kac-Moody central extension from the loop space

Source: https://mathoverflow.net/questions/315306

The question asks whether the central extension of an affine Kac-Moody algebra can be understood
through the geometry of the loop space LG. On the Lie algebra side the extension is given by
the loop space 2-form omega(X, Y) = (1 / 2 pi) times the integral over the circle of
kappa(X(t), Y'(t)), where kappa is an invariant symmetric form on the Lie algebra g. Main works in
the space of all continuously differentiable 2 pi periodic loops in g, where g is any real normed
space with a continuous Lie bracket beta (this covers every finite dimensional real Lie algebra)
and kappa is a continuous symmetric invariant bilinear form. It states:
1. loops are closed under the pointwise bracket, so they form the loop Lie algebra Lg;
2. omega is antisymmetric;
3. omega satisfies the Lie algebra 2-cocycle identity, so Lg x R with the bracket
   [(X, a), (Y, b)] = ([X, Y], omega(X, Y)) is a central extension;
4. omega vanishes when one argument is a constant loop, so the extension splits over g;
5. if kappa is nonzero, omega is not a coboundary: there is no linear functional phi with
   omega(X, Y) = phi([X, Y]) for all loops, so the central extension is nontrivial.
-/

namespace OMA.S_mo_315306

/-- A loop in `g`: a continuously differentiable `2 pi` periodic map from the real line. -/
def IsLoop {g : Type*} [NormedAddCommGroup g] [NormedSpace ℝ g] (X : ℝ → g) : Prop :=
  ContDiff ℝ 1 X ∧ Function.Periodic X (2 * Real.pi)

/-- The pointwise bracket of two loops. -/
noncomputable def loopBracket {g : Type*} [NormedAddCommGroup g] [NormedSpace ℝ g]
    (β : g →L[ℝ] g →L[ℝ] g) (X Y : ℝ → g) : ℝ → g :=
  fun θ => β (X θ) (Y θ)

/-- The Kac-Moody 2-form on the loop algebra: the mean of `kappa (X t) (Y' t)` over a period. -/
noncomputable def kmCocycle {g : Type*} [NormedAddCommGroup g] [NormedSpace ℝ g]
    (κ : g →L[ℝ] g →L[ℝ] ℝ) (X Y : ℝ → g) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), κ (X θ) (deriv Y θ)

theorem main : ∀ {g : Type*} [NormedAddCommGroup g] [NormedSpace ℝ g]
    (β : g →L[ℝ] g →L[ℝ] g) (κ : g →L[ℝ] g →L[ℝ] ℝ),
    (∀ x : g, β x x = 0) →
    (∀ x y z : g, β x (β y z) = β (β x y) z + β y (β x z)) →
    (∀ x y : g, κ x y = κ y x) →
    (∀ x y z : g, κ (β x y) z = κ x (β y z)) →
    (∀ X Y : ℝ → g, IsLoop X → IsLoop Y → IsLoop (loopBracket β X Y)) ∧
    (∀ X Y : ℝ → g, IsLoop X → IsLoop Y → kmCocycle κ X Y = -kmCocycle κ Y X) ∧
    (∀ X Y Z : ℝ → g, IsLoop X → IsLoop Y → IsLoop Z →
      kmCocycle κ (loopBracket β X Y) Z + kmCocycle κ (loopBracket β Y Z) X +
        kmCocycle κ (loopBracket β Z X) Y = 0) ∧
    (∀ (X : ℝ → g) (c : g), kmCocycle κ X (fun _ => c) = 0) ∧
    (κ ≠ 0 → ¬ ∃ φ : (ℝ → g) →ₗ[ℝ] ℝ, ∀ X Y : ℝ → g, IsLoop X → IsLoop Y →
      kmCocycle κ X Y = φ (loopBracket β X Y)) := by
  sorry

end OMA.S_mo_315306
