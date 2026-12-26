import Mathlib

/-!
# Local rings are exactly the points of the Zariski site, and Spec A is the universal localization

Source: https://math.stackexchange.com/questions/2302051
Credit: @Kay0k1

The post recalls that the topos Zar of sheaves on the opposite of the category of finitely presented rings, with the
Zariski topology, classifies local rings, and asks what this means for algebraic geometry.

A point of Zar is a flat functor on the site, that is a ring R (the functor A |-> Hom(A, R)), which is continuous: it
sends each covering family to a jointly surjective family.  The coverings of a finitely presented ring A are the
families A -> A[1/f_i], where f_1, ..., f_n generate the unit ideal.  The empty family covers the zero ring.

* FpRing m k g is the finitely presented ring Z[x_1, ..., x_m] / (g_1, ..., g_k).
* IsZariskiCover f says that the finite family f generates the unit ideal.
* FactorsThroughCover f phi says that the ring map phi : A -> R factors through one of the localizations A[1/f_i].

main says:
1. a commutative ring R is local if and only if every ring map from a finitely presented ring to R factors through a
   member of every Zariski covering (continuity of Hom(-, R)); so the Set-valued points of Zar are the local rings;
2. for a local ring R the same holds for every commutative ring A, finitely presented or not;
3. for every ring map phi : A -> R to a local ring there is exactly one prime p of A and exactly one local ring map
   A_p -> R through which phi factors; so the stalks A_p of Spec A are the universal local rings under A;
4. this prime is the preimage of the maximal ideal of R.
-/

namespace OMA.S_mse_2302051

/-- The finitely presented ring Z[x_1, ..., x_m] / (g_1, ..., g_k). -/
abbrev FpRing (m k : ℕ) (g : Fin k → MvPolynomial (Fin m) ℤ) : Type :=
  MvPolynomial (Fin m) ℤ ⧸ Ideal.span (Set.range g)

/-- The finite family f generates the unit ideal: the localizations at its members are a Zariski covering. -/
def IsZariskiCover {A : Type} [CommRing A] {n : ℕ} (f : Fin n → A) : Prop :=
  Ideal.span (Set.range f) = ⊤

/-- The ring map phi factors through the localization of A at one member of the family f. -/
def FactorsThroughCover {A R : Type} [CommRing A] [CommRing R] {n : ℕ} (f : Fin n → A) (φ : A →+* R) : Prop :=
  ∃ (i : Fin n) (ψ : Localization.Away (f i) →+* R), ψ.comp (algebraMap A (Localization.Away (f i))) = φ

theorem main :
    (∀ (R : Type) [CommRing R],
      IsLocalRing R ↔
        ∀ (m k : ℕ) (g : Fin k → MvPolynomial (Fin m) ℤ) (n : ℕ) (f : Fin n → FpRing m k g),
          IsZariskiCover f → ∀ φ : FpRing m k g →+* R, FactorsThroughCover f φ) ∧
    (∀ (R : Type) [CommRing R], IsLocalRing R →
      ∀ (A : Type) [CommRing A] (n : ℕ) (f : Fin n → A),
        IsZariskiCover f → ∀ φ : A →+* R, FactorsThroughCover f φ) ∧
    (∀ (A R : Type) [CommRing A] [CommRing R] [IsLocalRing R] (φ : A →+* R),
      ∃! p : PrimeSpectrum A, ∃! ψ : Localization.AtPrime p.asIdeal →+* R,
        IsLocalHom ψ ∧ ψ.comp (algebraMap A (Localization.AtPrime p.asIdeal)) = φ) ∧
    (∀ (A R : Type) [CommRing A] [CommRing R] [IsLocalRing R] (φ : A →+* R) (p : PrimeSpectrum A)
      (ψ : Localization.AtPrime p.asIdeal →+* R),
      IsLocalHom ψ → ψ.comp (algebraMap A (Localization.AtPrime p.asIdeal)) = φ →
        p.asIdeal = (IsLocalRing.maximalIdeal R).comap φ) := by
  sorry

end OMA.S_mse_2302051
