import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Ring

/-!
# A circle action on the coned E₈ plumbing
Source: https://mathoverflow.net/questions/407579
See the remark in A. Edmonds, A survey of group actions on 4-manifolds,
p. 5, and the warning about the cone in the question's comments.

Take the negative E₈ plumbing of complex line bundles of degree −2.
On the central sphere use weight zero on the base, one on the fiber.
Choose three disjoint base disks and plumb by interchanging coordinates.
Since the base action is trivial the disks can be centered anywhere.
Arms have lengths 1,2,4. The transition on each arm is
  (z,w) ↦ (1/z,z²w).
We verify equivariance and the weight recurrence: the jth sphere
(j starts at one) has incoming weights (j,1−j), outgoing (−j,j+1).
Thus the next plumbing swap gives exactly its required incoming action.
Use invariant disk neighborhoods and round corners equivariantly.

The central zero section is fixed. The first incoming chart just sees
this same section. In every distal chart only the origin is fixed;
it is shared with the next incoming chart if there is one. Hence there
are seven distinct isolated fixed points besides the central sphere.
No fixed point is on the boundary. The end fibers have stabilizers
of orders 2,3,5 by the final formula. Together with generic free
points and the fixed cone tip these give five orbit types near the tip.

Cone the boundary action by preserving the radial coordinate. The tip
is the only additional fixed point. Thus the fixed set is S² and eight
isolated points. Its pieces in the smooth part are submanifolds. The
ambient cone on the Poincaré sphere is singular at its tip (punctured
neighborhoods retain nontrivial fundamental group), so there is no
ambient manifold chart there. This is not the smoothable local model
of a circle action on a closed 4-manifold.
-/

open Real
namespace OMA.S_mo_407579

noncomputable def rot (a : ℤ) (t : ℝ) (z : ℂ) : ℂ :=
  (Circle.exp (a * t) : ℂ) * z

noncomputable def act (a b : ℤ) (t : ℝ) (p : ℂ × ℂ) :=
  (rot a t p.1, rot b t p.2)

noncomputable def changeChart (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1⁻¹, p.1 ^ 2 * p.2)

theorem main :
    (∀ a b t p, changeChart (act a b t p) = act (-a) (b + 2*a) t (changeChart p)) ∧
    (∀ j : ℤ, ∀ t p, changeChart (act j (1-j) t p) =
      act (-j) (j+1) t (changeChart p)) ∧
    (∀ a b t p, Prod.swap (act a b t p) = act b a t (Prod.swap p)) ∧
    (∀ a b (p : ℂ × ℂ), (∀ t, act a b t p = p) ↔
      (a = 0 ∨ p.1 = 0) ∧ (b = 0 ∨ p.2 = 0)) ∧
    (∀ j : ℤ, 0 < j → ∀ p : ℂ × ℂ,
      (∀ t, act (-j) (j+1) t p = p) ↔ p = (0,0)) ∧
    ∀ j : ℤ, ∀ t (w : ℂ), w ≠ 0 →
      (act (-j) (j+1) t (0,w) = (0,w) ↔
        ∃ n : ℤ, ((j+1 : ℤ) : ℝ) * t = n * (2 * π)) := by
  sorry

end OMA.S_mo_407579
