import Mathlib

universe u

namespace OMA.S_mo_111605

/-- A field valued point of the affine functor of points of R. -/
structure FieldPoint (R : Type u) [CommRing R] : Type (u + 1) where
  K : Type u
  [fld : Field K]
  hom : R →+* K

instance {R : Type u} [CommRing R] (x : FieldPoint R) : Field x.K := x.fld

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- y is obtained from x by a field extension. -/
def Extends (x y : FieldPoint R) : Prop := ∃ ι : x.K →+* y.K, ι.comp x.hom = y.hom

/-- Degree of the residue field extension of the prime cycle p along Spec φ.
It is zero when the extension is infinite. -/
noncomputable def degree (φ : R →+* S) (p : PrimeSpectrum S) : ℕ :=
  letI := (Ideal.ResidueField.map (p.asIdeal.comap φ) p.asIdeal φ rfl).toAlgebra
  Module.finrank (p.asIdeal.comap φ).ResidueField p.asIdeal.ResidueField

/-- Proper push forward of cycles along the morphism Spec S to Spec R given by φ. -/
noncomputable def push (φ : R →+* S) : (PrimeSpectrum S →₀ ℤ) →+ (PrimeSpectrum R →₀ ℤ) :=
  Finsupp.liftAddHom fun p =>
    (Finsupp.singleAddHom (⟨p.asIdeal.comap φ, inferInstance⟩ : PrimeSpectrum R)).comp
      (AddMonoidHom.mulLeft (degree φ p : ℤ))

/-- Prime cycles are exactly the field valued points up to field extension, push forward of
cycles is functorial, and along a closed immersion it is injective with all degrees one. -/
theorem main :
    (∀ (R : Type u) [CommRing R], ∃ e : Quot (Extends (R := R)) ≃ PrimeSpectrum R,
      ∀ x : FieldPoint R, (e (Quot.mk _ x)).asIdeal = RingHom.ker x.hom) ∧
    (∀ (R : Type u) [CommRing R], push (RingHom.id R) = AddMonoidHom.id _) ∧
    (∀ (R S T : Type u) [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (ψ : S →+* T),
      push (ψ.comp φ) = (push φ).comp (push ψ)) ∧
    (∀ (R S : Type u) [CommRing R] [CommRing S] (φ : R →+* S), Function.Surjective φ →
      (∀ p, degree φ p = 1) ∧ Function.Injective (push φ)) := by
  sorry

end OMA.S_mo_111605
