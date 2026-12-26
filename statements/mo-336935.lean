import Mathlib

/-!
# There is no spectrum functor for noncommutative spaces that is contravariant, extends Spec, and is Morita or derived invariant

Source: https://mathoverflow.net/questions/336935

The post compares Rosenberg's noncommutative algebraic geometry (abelian categories with a spectrum) with derived
noncommutative geometry, where a space is an enhanced triangulated category and no spectrum is used, and asks whether a
notion of spectrum could be introduced into derived noncommutative geometry.

We prove an obstruction, already visible for affine noncommutative spaces, that is for rings R with their categories of
modules Mod R and D(Mod R). A spectrum functor here is a contravariant functor F from rings to sets which, on commutative
rings, is the usual functor of prime spectra with its inverse image maps. Such functors exist. For each of them:

1. F(S) is empty for every ring S that receives a ring homomorphism from a 4 x 4 matrix ring over a ring in which 2 is
   invertible. (Reyes proved such a statement for 3 x 3 complex matrices from the Kochen-Specker theorem. We use the
   18 vector configuration of Cabello, Estebaranz and Garcia-Alcaine in dimension 4.)
2. F is not an invariant of the abelian category Mod R: there are rings R, S with equivalent module categories for which
   F(R) and F(S) are not in bijection.
3. F is not an invariant of the derived category D(Mod R) either.

So a spectrum which is defined from the category alone, abelian or derived, cannot be contravariantly functorial for all
ring homomorphisms and restrict to Spec. A spectrum in derived noncommutative geometry has to give up functoriality (as
Rosenberg's does, being functorial only for suitable localizations) or use more structure than the category, such as a
tensor product.
-/

open CategoryTheory

namespace OMA.S_mo_336935

/-- The functor of prime spectra on commutative rings, with values in sets. -/
def specPoints : CommRingCat.{0}ᵒᵖ ⥤ Type where
  obj R := PrimeSpectrum R.unop
  map f := TypeCat.ofHom (PrimeSpectrum.comap f.unop.hom)

/-- A contravariant functor from rings to sets extends Spec if its restriction to commutative rings is isomorphic to the
functor of prime spectra. -/
def ExtendsSpec (F : RingCat.{0}ᵒᵖ ⥤ Type) : Prop :=
  Nonempty ((forget₂ CommRingCat.{0} RingCat.{0}).op ⋙ F ≅ specPoints)

/-- The set of points that F assigns to the ring R. -/
abbrev pts (F : RingCat.{0}ᵒᵖ ⥤ Type) (R : Type) [Ring R] : Type := F.obj (Opposite.op (RingCat.of R))

/-- F depends only on the abelian category of modules. -/
def ModuleCategoryInvariant (F : RingCat.{0}ᵒᵖ ⥤ Type) : Prop :=
  ∀ (R S : Type) [Ring R] [Ring S], Nonempty (ModuleCat.{0} R ≌ ModuleCat.{0} S) → Nonempty (pts F R ≃ pts F S)

/-- F depends only on the derived category of modules. -/
def DerivedCategoryInvariant (F : RingCat.{0}ᵒᵖ ⥤ Type) : Prop :=
  ∀ (R S : Type) [Ring R] [Ring S] [HasDerivedCategory.{1} (ModuleCat.{0} R)] [HasDerivedCategory.{1} (ModuleCat.{0} S)],
    Nonempty (DerivedCategory (ModuleCat.{0} R) ≌ DerivedCategory (ModuleCat.{0} S)) → Nonempty (pts F R ≃ pts F S)

theorem main :
    (∃ F : RingCat.{0}ᵒᵖ ⥤ Type, ExtendsSpec F) ∧
    ∀ F : RingCat.{0}ᵒᵖ ⥤ Type, ExtendsSpec F →
      (∀ (R S : Type) [Ring R] [Ring S], IsUnit (2 : R) → (Matrix (Fin 4) (Fin 4) R →+* S) → IsEmpty (pts F S)) ∧
      ¬ ModuleCategoryInvariant F ∧ ¬ DerivedCategoryInvariant F := by
  sorry

end OMA.S_mo_336935
