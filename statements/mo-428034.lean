import Mathlib

/-!
Source: https://mathoverflow.net/questions/428034
Credit: @Kay0k1

Fundamental-group test for homology sphere candidates. The cyclic four-generator Higman relations force every map into an abelian group to vanish. The proof also gives the stronger vanishing for targets with central commutators. No manifold construction or smoothability conclusion.
-/

namespace OMA.S_mo_428034

theorem main :
  ∀ {G : Type} [Group G],
    (∀ x y z : G, (x*y*x⁻¹*y⁻¹)*z = z*(x*y*x⁻¹*y⁻¹)) →
    ∀ a b c d : G, a*b*a⁻¹ = b*b → b*c*b⁻¹ = c*c →
      c*d*c⁻¹ = d*d → d*a*d⁻¹ = a*a →
      a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by
  sorry

end OMA.S_mo_428034
