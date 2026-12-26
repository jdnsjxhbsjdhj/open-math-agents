import Mathlib

namespace OMA.S_mo_481995

/- Ramification obstruction in the local deformation model t^m = p. A normalized additive valuation forces the ramification index to be divisible by m, excluding unramified solutions for m greater than one. No realization as a variety deformation space or general lifting assertion. -/

theorem main :
    ∀ (R : Type) [CommRing R] [IsDomain R] (v : R → ℤ)
      (p t : R) (m : ℕ), (∀ x y, x ≠ 0 → y ≠ 0 → v (x*y) = v x + v y) →
      p ≠ 0 → 1 < m → t^m = p →
      (m : ℤ) ∣ v p ∧ v p ≠ 1 := by
  sorry

end OMA.S_mo_481995
