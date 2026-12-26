import Mathlib

/-!
Source: https://mathoverflow.net/questions/233090
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the two-point case, geometric core. For distinct unit vectors x, y in a real
inner product space (S^2 is the case of dimension 3) put r(x,y) = (x-y)/|x-y|. The
theorem shows r is a unit vector, r(y,x) = -r(x,y), r(x,-x) = x, and that the
straight-line paths from x to r and from y to -r stay strictly on opposite sides of
the hyperplane orthogonal to r, so they never vanish and never collide after
normalisation. This is the equivariant deformation of ordered pairs onto antipodal
pairs, giving B(S^2,2) homotopy equivalent to RP^2 and hence the ring
F_2[u]/(u^3); the ring itself and the cases n > 2 and RP^2 are not formalised.
-/

namespace OMA.S_mo_233090

open RealInnerProductSpace


theorem main :
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E),
    ‖x‖ = 1 → ‖y‖ = 1 → x ≠ y →
    let r : E → E → E := fun p q => (‖p - q‖)⁻¹ • (p - q)
    ‖r x y‖ = 1 ∧ r y x = - r x y ∧ r x (-x) = x ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      0 < ⟪(1 - t) • x + t • r x y, r x y⟫ ∧ ⟪(1 - t) • y - t • r x y, r x y⟫ < 0 := by
  sorry

end OMA.S_mo_233090
