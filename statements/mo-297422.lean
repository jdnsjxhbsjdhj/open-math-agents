import Mathlib

/-!
# A real surface with dense-looking but disconnected real points

Source: https://mathoverflow.net/questions/297422
Credit: @Kay0k1

The post asks for techniques proving that a geometrically unirational variety with
infinitely many rational points is not unirational over the base field, other than
non-density of rational points. Over the real numbers one such technique is topological:
for a smooth projective unirational variety the set of real points is connected, so a
disconnected real locus obstructs unirationality even when real points are plentiful. Main
verifies the two inputs for the affine conic bundle surface S : y^2 + z^2 = x (x - 1) (x + 1),
which is geometrically rational: (1) S has a real point over every x >= 1, so real points
are abundant; (2) the real locus of S is not connected, because no real point has
0 < x < 1 while the points (0,0,0) and (1,0,0) lie on S.
Scope: the two facts about this explicit affine real surface. The implication from
unirationality to connectedness of the real locus (which needs a smooth projective model),
twists by finite groups and general infinite base fields are not formalized, and no general
technique is established. Weak fit, flagged.
-/

namespace OMA.S_mo_297422

/-- Real points of the affine surface y^2 + z^2 = x (x - 1) (x + 1). -/
def S : Set (ℝ × ℝ × ℝ) :=
  {q | q.2.1 ^ 2 + q.2.2 ^ 2 = q.1 * (q.1 - 1) * (q.1 + 1)}

theorem main :
    (∀ x : ℝ, 1 ≤ x → ∃ y : ℝ, (x, y, (0 : ℝ)) ∈ S) ∧ ¬ IsPreconnected S := by
  sorry

end OMA.S_mo_297422
