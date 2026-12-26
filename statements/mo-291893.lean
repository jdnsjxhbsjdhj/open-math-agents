import Mathlib

namespace OMA.S_mo_291893

/- For the ideal of a point on the projective plane, the resolution by two copies of O(-1) with kernel O(-2) gives the displayed Whitney identity. In any commutative ring with H cubed zero and H squared nonzero, the unique total class is 1 + H squared. Its degree two component differs from the zero second class of the line bundle off the point. Only this intersection ring calculation is formalized. The resolution, geometric interpretation and integration are external. -/

theorem main : ∀ (R : Type) [CommRing R] (H C : R), H ^ 3 = 0 → H ^ 2 ≠ 0 →
    C * (1 - 2 * H) = (1 - H) ^ 2 → C = 1 + H ^ 2 ∧ C ≠ 1 := by sorry

end OMA.S_mo_291893
