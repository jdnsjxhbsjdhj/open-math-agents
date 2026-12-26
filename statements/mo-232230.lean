import Mathlib

/- Local obstruction to point modifications on a surface. If a scalar divides powers of both parameters forming a regular sequence in a domain, it is a unit. Here regularity is imposed directly on the two powers. This treats rank one and does not construct higher dimensional shtukas. -/
namespace OMA.S_mo_232230

theorem main : ∀ (R : Type) [CommRing R] [IsDomain R] (x y a : R),
    x ≠ 0 → (∀ z : R, x ∣ y * z → x ∣ z) →
    a ∣ x → a ∣ y → IsUnit a := by sorry

end OMA.S_mo_232230
