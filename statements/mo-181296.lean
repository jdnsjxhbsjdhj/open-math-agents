import Mathlib

namespace OMA.S_mo_181296

/- Reduced special fiber criterion for a projective hypersurface chart such as xy = pz². If reduction gives the product of two distinct prime factors, the principal ideal is radical and is the intersection of the component ideals. This concerns reducedness on such charts only. Construction for an arbitrary local ring and smoothness are outside scope. -/

theorem main :
    ∀ (R : Type) [CommRing R] [IsDomain R] (x y : R),
      Prime x → Prime y → ¬ y ∣ x →
      Ideal.span ({x*y} : Set R) = Ideal.span ({x} : Set R) ⊓ Ideal.span ({y} : Set R) ∧
      ∀ (z : R) (n : ℕ), z^n ∈ Ideal.span ({x*y} : Set R) →
        z ∈ Ideal.span ({x*y} : Set R) := by
  sorry

end OMA.S_mo_181296
