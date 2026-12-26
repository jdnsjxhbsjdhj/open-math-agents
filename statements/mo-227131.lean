import Mathlib

/-!
# Azumaya algebras off a closed subset of codimension at least two, and derived equivalence

Source: https://mathoverflow.net/questions/227131

Let 𝓑 be a coherent sheaf of algebras on a smooth variety X whose restriction to X - Z is Azumaya, where Z is closed of
codimension at least 2. The post asks for a variety X' and a sheaf of Azumaya algebras 𝒜 on X' with an equivalence of
D^b(X, 𝓑) and D^b(X', 𝒜). We determine what happens in terms of the behaviour of 𝓑 along Z.

1. If 𝓑 is locally free, then 𝓑 is already Azumaya on all of X, so X' = X and 𝒜 = 𝓑 work. The statement is local on X,
   so X is the spectrum of a Noetherian ring R and 𝓑 is given by an R-algebra B that is finite and projective as a module.
   No regularity of R is needed.
2. For general coherent 𝓑 the expected statement fails. On the affine plane, with Z the origin, there is a finite algebra B
   (the product of the ring of functions and the skyscraper at the origin) that is Azumaya off the origin, but D^b of
   B-modules is not equivalent, by any functor compatible with the shifts, to D^b of A-modules for any Azumaya algebra A
   over any integral domain S, that is for any integral affine X'.
-/

open CategoryTheory TensorProduct

namespace OMA.S_mo_227131

/-- The bounded derived category of left modules over a ring. -/
abbrev Db (A : Type) [Ring A] [HasDerivedCategory.{1} (ModuleCat.{0} A)] := DerivedCategory.Bounded (ModuleCat.{0} A)

/-- The restriction of an algebra to the local ring at a prime ideal is Azumaya. -/
def AzumayaAt (R B : Type) [CommRing R] [Ring B] [Algebra R B] (p : PrimeSpectrum R) : Prop :=
  IsAzumaya (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal ⊗[R] B)

/-- The ring of functions on the affine plane. -/
abbrev Plane := MvPolynomial (Fin 2) ℂ

/-- The maximal ideal of the origin. -/
noncomputable def origin : Ideal Plane := RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ℂ))

theorem main :
    (∀ (R B : Type) [CommRing R] [IsNoetherianRing R] [Ring B] [Algebra R B] [Module.Finite R B] [Module.Projective R B]
      (Z : Set (PrimeSpectrum R)), (∀ p ∈ Z, 2 ≤ p.asIdeal.height) → (∀ p, p ∉ Z → AzumayaAt R B p) → IsAzumaya R B) ∧
    ∃ (B : Type) (_ : Ring B) (_ : Algebra Plane B), Module.Finite Plane B ∧
      (∀ p : PrimeSpectrum Plane, p.asIdeal ≠ origin → AzumayaAt Plane B p) ∧
      ∀ (S A : Type) [CommRing S] [IsDomain S] [Ring A] [Algebra S A] [IsAzumaya S A]
        [HasDerivedCategory.{1} (ModuleCat.{0} B)] [HasDerivedCategory.{1} (ModuleCat.{0} A)]
        (F : Db B ⥤ Db A) [F.CommShift ℤ], ¬ F.IsEquivalence := by
  sorry

end OMA.S_mo_227131
