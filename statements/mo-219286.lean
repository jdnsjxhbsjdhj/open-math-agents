import Mathlib

/-!
# The infinity-groupoid of closed connected 1-manifolds is the component of the circle in the universe

Source: https://mathoverflow.net/questions/219286
Credit: @Kay0k1

The post asks for a definition in homotopy type theory of an infinity-groupoid whose points are the n-manifolds, whose
paths are the diffeomorphisms, whose higher paths are the isotopies, and so on.

In dimension 1 there is a simple definition.  Every closed connected 1-manifold is a circle, so the groupoid is the
classifying space of the group of self-homeomorphisms of the circle.  Homotopy type theory has the type of all types X
which are merely equal to the circle; it is the classifying space of the self-homotopy equivalences of the circle.  The
two agree if the inclusion of the homeomorphisms into the self-homotopy equivalences is a homotopy equivalence.

The theorem proves this comparison.  In the space of continuous maps from the circle to itself, with the compact-open
topology, the self-homotopy equivalences deform to the rotations and reflections, the group O(2).  The deformation
fixes O(2), and it stays in the set of homeomorphisms if it starts there.  Hence the inclusion of the homeomorphisms is a
homotopy equivalence.
-/

namespace OMA.S_mo_219286

/-- The self-homotopy equivalences of the circle. -/
def homotopyEquivalences : Set C(Circle, Circle) :=
  {f | ∃ g : C(Circle, Circle), (f.comp g).Homotopic (ContinuousMap.id Circle) ∧
    (g.comp f).Homotopic (ContinuousMap.id Circle)}

/-- The self-homeomorphisms of the circle: a continuous bijection of a compact Hausdorff space is a homeomorphism. -/
def homeomorphisms : Set C(Circle, Circle) := {f | Function.Bijective f}

/-- The rotations and reflections of the circle, that is, the group `O(2)`. -/
def isometries : Set C(Circle, Circle) := {f | ∃ c : Circle, (∀ z, f z = c * z) ∨ ∀ z, f z = c * z⁻¹}

theorem main :
    isometries ⊆ homeomorphisms ∧ homeomorphisms ⊆ homotopyEquivalences ∧
    -- a deformation of the homotopy equivalences, and of the homeomorphisms, to `O(2)`
    (∃ H : C(unitInterval × homotopyEquivalences, homotopyEquivalences),
      (∀ f, H (0, f) = f) ∧ (∀ f, (H (1, f) : C(Circle, Circle)) ∈ isometries) ∧
      (∀ (t : unitInterval) (f : homotopyEquivalences), (f : C(Circle, Circle)) ∈ isometries →
        H (t, f) = f) ∧
      (∀ (t : unitInterval) (f : homotopyEquivalences), (f : C(Circle, Circle)) ∈ homeomorphisms →
        (H (t, f) : C(Circle, Circle)) ∈ homeomorphisms)) ∧
    -- the inclusion of the homeomorphisms is a homotopy equivalence
    ∃ e : ContinuousMap.HomotopyEquiv homeomorphisms homotopyEquivalences,
      ∀ f, (e.toFun f : C(Circle, Circle)) = f := by
  sorry

end OMA.S_mo_219286
