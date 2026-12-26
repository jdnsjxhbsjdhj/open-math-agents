import Mathlib

/-!
# The projection from an elliptic cone does not extend over the vertex

Source: https://mathoverflow.net/questions/289610
Credit: @Kay0k1

The post asks for examples of spaces with worse than rational singularities whose Albanese
morphism is not well defined. The standard example is the cone X over an elliptic curve E:
its resolution is a line bundle over E, whose Albanese map is the projection to E, and this
projection restricts to an isomorphism on the exceptional curve, which is contracted to the
vertex of X; so the map does not descend to X. Main verifies this failure concretely on the
real affine cone y^2 z = x^3 - x z^2 over the curve E : y^2 = x^3 - x. The function x / z
is a coordinate of the projection from the cone to E, and main shows it has no limit at the
vertex: for no real number L is x / z close to L at all points of the cone with z nonzero
near the origin. The proof uses the two rulings through the points (1 : 0 : 1) and
(0 : 0 : 1) of E, on which the function is constantly 1 and 0.
Scope: non-extendability of this one coordinate function at the vertex of one real affine
cone. Kahler spaces, rational singularities, the Albanese variety and its universal property
are not formalized. Weak fit, flagged.
-/

namespace OMA.S_mo_289610

theorem main :
    ∀ L : ℝ, ¬ (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y z : ℝ,
      y ^ 2 * z = x ^ 3 - x * z ^ 2 → z ≠ 0 → |x| < δ → |y| < δ → |z| < δ →
        |x / z - L| < ε) := by
  sorry

end OMA.S_mo_289610
