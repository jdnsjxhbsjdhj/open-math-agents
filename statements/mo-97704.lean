import Mathlib

/-!
# Local parametrization and Noether normalization: finite injective maps are branched coverings

Source: https://mathoverflow.net/questions/97704

The question asks whether the local parametrization theorem (a germ of variety is a finite
branched covering of a coordinate space) and the Noether normalization theorem (its algebra
admits a finite injective homomorphism from the ring of the coordinate space) say the same thing
in geometric and in algebraic language. The theorem proves the dictionary between the two
conclusions, for arbitrary commutative rings R (coordinate ring of the base) and A (functions on
the variety).

First part: for reduced R, the structure map R to A is injective and finite if and only if A is
of finite type over R, every point of the base lifts to Spec A, and the projection is a proper map
in the sense that it stays closed after multiplying with a line.

Second part: if R and A are domains of characteristic zero and R to A is injective and finite,
then the geometric fibres over all points of the base are finite and nonempty, and outside the
branch locus, a hypersurface g = 0 of the base with g nonzero, every fibre has exactly as many
points as the rank of A over R. This is the finite branched covering with constant sheet number.

The rings may be rings of germs of holomorphic functions, but points are taken in the sense of
prime spectra and homomorphisms to algebraically closed fields; the existence of the finite map,
the choice of linear coordinates, and the topology of representatives of germs are not treated.
-/

namespace OMA.S_mo_97704

open Polynomial

/-- The points of the variety with ring A, with values in Ω, lying over the point x of the base. -/
def Fibre {R : Type} (A : Type) {Ω : Type} [CommRing R] [CommRing A] [Algebra R A] [Field Ω]
    (x : R →+* Ω) : Type :=
  {y : A →+* Ω // y.comp (algebraMap R A) = x}

theorem main :
    (∀ (R A : Type) [CommRing R] [IsReduced R] [CommRing A] [Algebra R A],
      (Function.Injective (algebraMap R A) ∧ Module.Finite R A) ↔
        (Algebra.FiniteType R A ∧
          Function.Surjective (PrimeSpectrum.comap (algebraMap R A)) ∧
          IsClosedMap (PrimeSpectrum.comap (mapRingHom (algebraMap R A))))) ∧
    (∀ (R A : Type) [CommRing R] [IsDomain R] [CharZero R] [CommRing A] [IsDomain A]
      [Algebra R A], Function.Injective (algebraMap R A) → Module.Finite R A →
      ∃ g : R, g ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : R →+* Ω),
        Finite (Fibre A x) ∧ Nonempty (Fibre A x) ∧
          (x g ≠ 0 → Nat.card (Fibre A x) = Module.finrank R A)) := by
  sorry

end OMA.S_mo_97704
