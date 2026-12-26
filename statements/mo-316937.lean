import Mathlib

namespace OMA.S_mo_316937

/- Pointwise curvature calculation for a product of two hyperbolic curves. In real orthonormal coordinates the negative sum of squared area forms contracts to minus the metric, with a negative factor plane and a zero mixed plane. This uses the product curvature formula as model and does not construct closed quotients or prove global nonhomogeneity. -/

abbrev V := (ℝ × ℝ) × (ℝ × ℝ)
noncomputable def curv (x y : V) : ℝ :=
  -((x.1.1*y.1.2 - x.1.2*y.1.1)^2 + (x.2.1*y.2.2 - x.2.2*y.2.1)^2)
noncomputable def e₁ : V := ((1,0),(0,0))
noncomputable def e₂ : V := ((0,1),(0,0))
noncomputable def e₃ : V := ((0,0),(1,0))
noncomputable def e₄ : V := ((0,0),(0,1))

theorem main :
    ∀ (x : V),
      curv x e₁ + curv x e₂ + curv x e₃ + curv x e₄ =
        -(x.1.1^2 + x.1.2^2 + x.2.1^2 + x.2.2^2) ∧
      curv e₁ e₂ = -1 ∧ curv e₁ e₃ = 0 := by
  sorry

end OMA.S_mo_316937
