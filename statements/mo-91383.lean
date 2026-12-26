import Mathlib

/- SL₂ monomial model over any field. Every binary monomial of degree 2d+m factors into d quadrics from X², XY, Y² and a degree m section. This gives the graded spanning step for T*P¹ under the standard coordinate identification. Geometry and higher rank are outside scope. -/
namespace OMA.S_mo_91383

theorem main : ∀ (d m i : ℕ), i ≤ 2*d + m →
    ∃ a b c j : ℕ, a+b+c = d ∧ j ≤ m ∧
      ∀ (K : Type) [Field K] (x y : K),
        x^i * y^(2*d+m-i) =
          (x^2)^a * (x*y)^b * (y^2)^c * (x^j * y^(m-j)) := by sorry

end OMA.S_mo_91383
