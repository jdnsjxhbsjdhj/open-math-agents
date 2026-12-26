import Mathlib

/- A place where the standard etale local form is used: over a Henselian local ring R, every point of an etale R-algebra S with values in the residue field lifts uniquely to an R-point of S. -/
namespace OMA.S_mo_315921

theorem main : ∀ (R : Type) [CommRing R] [HenselianLocalRing R] (S : Type) [CommRing S]
    [Algebra R S] [Algebra.Etale R S] (φ₀ : S →ₐ[R] IsLocalRing.ResidueField R),
    ∃! φ : S →ₐ[R] R, ∀ x, IsLocalRing.residue R (φ x) = φ₀ x := by
  sorry

end OMA.S_mo_315921
