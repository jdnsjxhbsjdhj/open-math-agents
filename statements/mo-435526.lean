import Mathlib

/-!
# First order deformations of a map to a quotient stack form the groupoid of a two-term complex

Source: https://mathoverflow.net/questions/435526
Credit: @Kay0k1

The post asks whether the linear deformations of a morphism f from X to a smooth stack Y are
given by H^0(X, f^* T_Y) for the two-term tangent complex T_Y, as for schemes. The correct
answer is that the deformations form a groupoid, not a set: after choosing a presentation the
pulled back tangent complex is a two-term complex d : g -> V (infinitesimal symmetries in
degree -1, deformations of the lift in degree 0), objects are elements of V, and an arrow
from v to v' is an element xi of g with v' = v + d xi. Main proves, for any linear map
d : g -> V of modules over a commutative ring: (1) being isomorphic is an equivalence
relation; (2) two deformations are isomorphic exactly when they agree in V / im d = H^0, so
the prediction of the post is right for isomorphism classes; (3) the automorphisms of any
deformation are ker d = H^(-1), the part the prediction misses; (4) when d = 0 isomorphism
is equality, recovering the rigid scheme-like answer.
Scope: only the linear algebra of the action groupoid of a two-term complex. Stacks, the
cotangent complex, hypercohomology on X and the identification of the deformation groupoid
with this model are not formalized. Partial fit (model only), flagged.
-/

namespace OMA.S_mo_435526

/-- Two deformations v, v' are isomorphic when they differ by the image of an
infinitesimal symmetry. -/
def Iso {R g V : Type} [CommRing R] [AddCommGroup g] [AddCommGroup V] [Module R g]
    [Module R V] (d : g →ₗ[R] V) (v v' : V) : Prop :=
  ∃ ξ : g, v' = v + d ξ

theorem main :
    ∀ (R g V : Type) [CommRing R] [AddCommGroup g] [AddCommGroup V] [Module R g]
      [Module R V] (d : g →ₗ[R] V),
      Equivalence (Iso d) ∧
      (∀ v v' : V, Iso d v v' ↔
        (LinearMap.range d).mkQ v = (LinearMap.range d).mkQ v') ∧
      (∀ v : V, {ξ : g | v + d ξ = v} = (LinearMap.ker d : Set g)) ∧
      (d = 0 → ∀ v v' : V, Iso d v v' ↔ v = v') := by
  sorry

end OMA.S_mo_435526
