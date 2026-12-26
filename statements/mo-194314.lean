import Mathlib

/- Affine Koszul model for a codimension two complete intersection. For a regular pair the two free maps are exact through the ideal and the quotient kernel. No global toric resolution or gluing is claimed. -/
namespace OMA.S_mo_194314

theorem main : ∀ (R : Type) [CommRing R] (x y : R),
    (∀ a, x*a = 0 → a = 0) →
    (∀ b, x ∣ y*b → x ∣ b) →
    Function.Injective (fun t : R => (-y*t,x*t)) ∧
    (∀ a b : R, x*a + y*b = 0 ↔ ∃ t : R, a = -y*t ∧ b = x*t) ∧
    ∀ z : R, Ideal.Quotient.mk (Ideal.span ({x,y} : Set R)) z = 0 ↔
      ∃ a b : R, z = x*a + y*b := by
  sorry

end OMA.S_mo_194314
