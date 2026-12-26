import Mathlib

/-!
# Zariski decomposition on the blown up plane and restriction to ample curves

Source: https://mathoverflow.net/questions/280643
Credit: @Kay0k1

The question: for a pseudo-effective line bundle L with a metric h of minimal singularities, is the
locus of members H of an ample linear system for which the restriction of h is again of minimal
singularities Zariski open. Exact model: X the blow up of the plane at a point, with hyperplane
class H and exceptional curve E, classes written as pairs (x, y) for x H + y E, and intersection
form q with H^2 = 1, E^2 = -1, H E = 0. Take L = H + E. Main proves the numerical facts behind
this example. (1) For rational c, the class L - c E is nef (non-negative on the generators E and
H - E of the cone of curves) exactly when 1 <= c <= 2, so the negative part of the Zariski
decomposition of L is exactly 1 * E, with positive part H orthogonal to E and E^2 < 0. (2) Every
ample class a H - b E (that is 0 < b < a) meets E positively and L has positive degree on it.
Consequence, not formalized: a metric of minimal singularities on L has Lelong number 1 along E,
so its restriction to any curve C in an ample system has poles at the points of C on E, while
L restricted to C has positive degree and its minimal metric is smooth. So in this example the
locus of the question is empty for every ample system. Scope: only the intersection numbers are
formalized, the metric statements are the standard translation and are not formalized. The
general question and the supercanonical case are not answered. Partial fit.
-/

namespace OMA.S_mo_280643

/-- Intersection form on the blow up of the plane at a point, in the basis H, E. -/
def q (u v : ℚ × ℚ) : ℚ := u.1 * v.1 - u.2 * v.2

theorem main :
    (∀ c : ℚ, (0 ≤ q (1, 1 - c) (0, 1) ∧ 0 ≤ q (1, 1 - c) (1, -1)) ↔ (1 ≤ c ∧ c ≤ 2)) ∧
    q (1, 0) (0, 1) = 0 ∧ q (0, 1) (0, 1) < 0 ∧
    (∀ a b : ℚ, 0 < b → b < a → (0 < q (a, -b) (0, 1) ∧ 0 < q (1, 1) (a, -b))) := by
  sorry

end OMA.S_mo_280643
