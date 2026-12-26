import Mathlib

/-!
# A Chatelet surface without rational points: Iskovskikh's counterexample to the Hasse principle

Source: https://mathoverflow.net/questions/180701

The post asks for which classes of surfaces over number fields the descent obstruction is known to be the only obstruction
to the Hasse principle, and mentions Chatelet surfaces over Q. For Chatelet surfaces
y^2 - a z^2 = P(x), with P of degree 4, Colliot-Thelene, Sansuc and Swinnerton-Dyer proved that the Brauer-Manin
obstruction, which for these surfaces coincides with the descent obstruction by the universal torsor, is the only one.
The obstruction is not empty: the standard example is the surface of Iskovskikh

  y^2 + z^2 = (3 - x^2) (x^2 - 2),

which has points over R and over every Q_p but no rational point; the descent obstruction explains this.

`main` states:
1. The surface has no rational point (on the affine model above).
2. It has real points, and its real points lie exactly over the x with 2 <= x^2 <= 3, an interval with many rational x.
-/

namespace OMA.S_mo_180701

/-- The affine equation of the Chatelet surface of Iskovskikh. -/
def Isk {R : Type} [CommRing R] (x y z : R) : Prop := y ^ 2 + z ^ 2 = (3 - x ^ 2) * (x ^ 2 - 2)

theorem main :
    (¬ ∃ x y z : ℚ, Isk x y z) ∧
    (∃ x y z : ℝ, Isk x y z) ∧
    (∀ x : ℝ, (∃ y z : ℝ, Isk x y z) ↔ 2 ≤ x ^ 2 ∧ x ^ 2 ≤ 3) := by
  sorry

end OMA.S_mo_180701
