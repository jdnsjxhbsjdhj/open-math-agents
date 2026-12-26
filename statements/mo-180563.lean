import Mathlib

/- Puncture balanced shear coordinates on the tetrahedron triangulation of the four punctured sphere. Coordinates are ordered by the edges 01 02 03 12 13 23. The balance conditions cut out exactly the plane where opposite edges agree and the three values sum to zero. Every rational point of the plane is a nonnegative multiple of an integral point, rational points are dense, and a point with irrational slope is no real multiple of any rational vector. Laminations, the Thurston shear coordinate map and the claim that no other points are uncovered are not formalized. -/
namespace OMA.S_mo_180563

def plane (a b : ℝ) : Fin 6 → ℝ := ![a, b, -a - b, -a - b, b, a]

theorem main :
    (∀ e01 e02 e03 e12 e13 e23 : ℝ,
      (e01 + e02 + e03 = 0 ∧ e01 + e12 + e13 = 0 ∧ e02 + e12 + e23 = 0 ∧ e03 + e13 + e23 = 0) ↔
        ![e01, e02, e03, e12, e13, e23] = plane e01 e02) ∧
    (∀ a b : ℚ, ∃ t : ℝ, 0 < t ∧ ∃ m n : ℤ, plane a b = t • plane m n) ∧
    (∀ a b ε : ℝ, 0 < ε → ∃ q r : ℚ, ∀ i, |plane a b i - plane q r i| < ε) ∧
    (∀ a b : ℝ, a ≠ 0 → Irrational (b / a) →
      ∀ (t : ℝ) (w : Fin 6 → ℚ), plane a b ≠ fun i => t * (w i : ℝ)) ∧
    Irrational (Real.sqrt 2 / 1) := by
  sorry

end OMA.S_mo_180563
