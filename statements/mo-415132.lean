import Mathlib

/- Smoothness of the relative Douady space of points of a family of surfaces, the step that makes Douady spaces of
deformation equivalent surfaces deformation equivalent. If a smooth proper family of surfaces over a base B is given,
its relative Douady space of n points is proper over B with fibres the Douady spaces of the fibres, and it is a
deformation of them as soon as it is smooth over B. Smoothness is an infinitesimal lifting property over local
Artinian bases, and since a zero dimensional subspace lies in finitely many coordinate charts, on which the family is
a product, it is the lifting property for zero dimensional subschemes of the affine plane.
That property is proved here. Let A be a local algebra over the rationals with nilpotent maximal ideal and B a
nonzero quotient of A. Then every family over B of length n subschemes of the affine plane is the restriction of a
family over A. The existence and properness of the relative Douady space and the reduction to charts are not
formalised. -/
namespace OMA.S_mo_415132

open MvPolynomial

/-- The ideal J defines a family over R of closed subschemes of the affine plane of length n: its quotient ring is
free of rank n over R. -/
def IsFamily (n : ℕ) {R : Type} [CommRing R] (J : Ideal (MvPolynomial (Fin 2) R)) : Prop :=
  Nonempty ((MvPolynomial (Fin 2) R ⧸ J) ≃ₗ[R] (Fin n → R))

theorem main :
    ∀ (n : ℕ) (A B : Type) [CommRing A] [CommRing B] [IsLocalRing A] [Algebra ℚ A] [Nontrivial B]
      (f : A →+* B), Function.Surjective f → IsNilpotent (IsLocalRing.maximalIdeal A) →
      ∀ J : Ideal (MvPolynomial (Fin 2) B), IsFamily n J →
        ∃ J' : Ideal (MvPolynomial (Fin 2) A), IsFamily n J' ∧ J'.map (MvPolynomial.map f) = J := by
  sorry

end OMA.S_mo_415132
