import Mathlib

/- Split conic bundle chart over any field, including a rational function field in two variables. Projection from the origin parametrizes the punctured affine conic and the inverse is unique. This treats the rational section mechanism only and gives no nonrational moduli example. -/
namespace OMA.S_mo_386382

theorem main : ∀ (K : Type) [Field K] (a b x y : K), b ≠ 0 →
    (x ≠ 0 ∧ y ^ 2 = a * x ^ 2 + b * x ↔
      ∃! t : K, t ^ 2 ≠ a ∧ x = b / (t ^ 2 - a) ∧ y = t * x) := by
  sorry

end OMA.S_mo_386382
