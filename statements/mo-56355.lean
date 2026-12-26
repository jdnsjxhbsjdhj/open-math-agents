import Mathlib

/- Affine Cartier intersection. For a regular equation f and ideal J, multiplication by f identifies the kernel of f on R/J with (f) ∩ J modulo fJ. This computes the degree-one term of the tensor resolution on representatives, without global derived categories. -/
namespace OMA.S_mo_56355

theorem main : ∀ (R : Type) [CommRing R] (f : R) (J : Ideal R),
    Function.Injective (fun r : R => f * r) →
    (∀ z : R, z ∈ Ideal.span {f} ⊓ J ↔ ∃ r : R, f * r ∈ J ∧ f * r = z) ∧
    (∀ r s : R, f * r - f * s ∈ Ideal.span {f} * J ↔ r - s ∈ J) := by
  sorry

end OMA.S_mo_56355
