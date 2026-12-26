import Mathlib

/- Finite real triangle-count model with coproduct transpose to product in orthonormal bases. The composite has quadratic form equal to a sum of squares and kernel equal to that of the coproduct. No geometric adjointness or Floer transversality is asserted. -/
namespace OMA.S_mo_393722

theorem main :
    ∀ (X Y : Type) [Fintype X] [Fintype Y] (m : X → Y → ℝ)
      (v : X → ℝ),
      let d := fun y => ∑ x, m x y * v x
      let w := fun x => ∑ y, m x y * d y
      (∑ x, v x * w x) = ∑ y, (d y)^2 ∧
        ((∀ x, w x = 0) ↔ ∀ y, d y = 0) := by
  sorry

end OMA.S_mo_393722
