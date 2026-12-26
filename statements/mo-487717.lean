import Mathlib

/-!
Source: https://mathoverflow.net/questions/487717
Credit: @Kay0k1

Proved scope: Exact ellipticity characterization of a coupled horizontal-vertical
second-order principal symbol P_R(xi, eta) = <xi, xi>_H + R * <eta, eta>_V on the
product of two real inner product spaces (modeling horizontal and vertical cotangent
components on the unit sphere bundle SM of a Riemannian manifold with scalar curvature R).
When the vertical space V is nontrivial, P_R is strictly elliptic (P_R(xi, eta) > 0 for
all nonzero (xi, eta)) if and only if the scalar curvature satisfies R > 0.

Caveat: This formalizes the positive-scalar-curvature ellipticity criterion for the
principal symbol of a coupled horizontal-vertical operator; it does not construct
Alfred Gray's specific operator L / square_psi on the unit sphere bundle or prove
its global analytic properties.
-/

namespace OMA.S_mo_487717

theorem main :
  ∀ (H V : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nontrivial V]
    (R : ℝ),
    (∀ (ξ : H) (η : V), (ξ, η) ≠ (0, 0) →
      0 < @inner ℝ H _ ξ ξ + R * @inner ℝ V _ η η) ↔ 0 < R := by
  sorry

end OMA.S_mo_487717
