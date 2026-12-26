import Mathlib

/-!
# Quarter pinching from constant holomorphic sectional curvature

Source: https://mathoverflow.net/questions/211477
Credit: @Kay0k1

Pointwise curvature algebra behind comparison theorems for complex space forms. On a
real inner product space with an orthogonal complex structure J, curv is the curvature
tensor of constant holomorphic sectional curvature c. Main states that for c nonnegative
every sectional curvature lies in the interval from c/4 to c and holomorphic planes attain
c. Scope: linear algebra of the model tensor at one point only; no Toponogov triangle
comparison on manifolds is formalized and the reference request itself is not answered.
-/

namespace OMA.S_mo_211477

open scoped RealInnerProductSpace InnerProductSpace

noncomputable def curv {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (J : V →ₗ[ℝ] V) (c : ℝ) (x y z : V) : V :=
  (c / 4) • (⟪y, z⟫_ℝ • x - ⟪x, z⟫_ℝ • y + ⟪J y, z⟫_ℝ • J x - ⟪J x, z⟫_ℝ • J y
    - (2 * ⟪J x, y⟫_ℝ) • J z)

theorem main :
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (J : V →ₗ[ℝ] V),
      (∀ x, J (J x) = -x) → (∀ x y, ⟪J x, J y⟫_ℝ = ⟪x, y⟫_ℝ) →
      ∀ c : ℝ, 0 ≤ c →
        (∀ x y : V, ‖x‖ = 1 → ‖y‖ = 1 → ⟪x, y⟫_ℝ = 0 →
          c / 4 ≤ ⟪curv J c x y y, x⟫_ℝ ∧ ⟪curv J c x y y, x⟫_ℝ ≤ c) ∧
        (∀ x : V, ‖x‖ = 1 → ⟪curv J c x (J x) (J x), x⟫_ℝ = c) := by
  sorry

end OMA.S_mo_211477
