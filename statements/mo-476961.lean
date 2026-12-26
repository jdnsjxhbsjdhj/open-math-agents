import Mathlib

/-!
# Coproducts of presentably symmetric monoidal categories and non-invertible transformations

Source: https://mathoverflow.net/questions/476961

Let `A` and `B` be presentably symmetric monoidal `∞`-categories. Their tensor product `A ⊗ B` is the
coproduct of `A` and `B` in the `∞`-category of presentably symmetric monoidal `∞`-categories and
symmetric monoidal left adjoints. So for every `C` the comparison functor
`θ : Fun^{⊗,L}(A ⊗ B, C) → Fun^{⊗,L}(A, C) × Fun^{⊗,L}(B, C)` is an equivalence on maximal
subgroupoids, and the question is whether `θ` itself is an equivalence of `∞`-categories, that is
whether it also controls non-invertible symmetric monoidal transformations.

The theorem below is the statement for ordinary categories: if `T` with `i : A → T` and `j : B → T`
has the property that `θ` is an equivalence on maximal subgroupoids for all `C`, then `θ` is an
equivalence of categories for all `C`. Here presentably symmetric monoidal categories are locally
presentable categories with a symmetric monoidal structure whose tensor product preserves small
colimits in each variable, and the objects of `Fun^{⊗,L}` are strong symmetric monoidal functors that
preserve small colimits, with monoidal natural transformations as morphisms.
-/

namespace OMA.S_mo_476961

open CategoryTheory Limits MonoidalCategory

universe w

/-- Presentably symmetric monoidal categories. (Locally presentable categories have all limits; the
existence of pullbacks is recorded as a field.) -/
structure PrSym : Type (w + 2) where
  /-- the category -/
  carrier : Type (w + 1)
  [category : Category.{w} carrier]
  [monoidal : MonoidalCategory carrier]
  [symmetric : SymmetricCategory carrier]
  [presentable : IsLocallyPresentable.{w} carrier]
  [pullbacks : HasPullbacks carrier]
  [preservesLeft : ∀ X : carrier, PreservesColimitsOfSize.{w, w} (tensorLeft X)]
  [preservesRight : ∀ X : carrier, PreservesColimitsOfSize.{w, w} (tensorRight X)]

instance (A : PrSym.{w}) : Category.{w} A.carrier := A.category
instance (A : PrSym.{w}) : MonoidalCategory A.carrier := A.monoidal
instance (A : PrSym.{w}) : SymmetricCategory A.carrier := A.symmetric
instance (A : PrSym.{w}) : IsLocallyPresentable.{w} A.carrier := A.presentable
instance (A : PrSym.{w}) : HasPullbacks A.carrier := A.pullbacks
instance (A : PrSym.{w}) (X : A.carrier) :
    PreservesColimitsOfSize.{w, w} (tensorLeft X) := A.preservesLeft X
instance (A : PrSym.{w}) (X : A.carrier) :
    PreservesColimitsOfSize.{w, w} (tensorRight X) := A.preservesRight X

/-- The objects of `Fun^{⊗,L}(A, B)`: strong symmetric monoidal functors that preserve small
colimits. -/
structure SymFunctor (A B : PrSym.{w}) where
  /-- the functor -/
  F : A.carrier ⥤ B.carrier
  [braided : F.Braided]
  [preserves : PreservesColimitsOfSize.{w, w} F]

instance {A B : PrSym.{w}} (G : SymFunctor A B) : G.F.Braided := G.braided
instance {A B : PrSym.{w}} (G : SymFunctor A B) :
    PreservesColimitsOfSize.{w, w} G.F := G.preserves

/-- The category `Fun^{⊗,L}(A, B)`; the morphisms are the monoidal natural transformations. -/
instance (A B : PrSym.{w}) : Category (SymFunctor A B) where
  Hom G H := {α : G.F ⟶ H.F // NatTrans.IsMonoidal α}
  id G := ⟨𝟙 G.F, inferInstance⟩
  comp α β := ⟨α.1 ≫ β.1, haveI := α.2; haveI := β.2; inferInstance⟩

/-- Restriction along `i : A → B`. -/
def restrict {A B : PrSym.{w}} (i : SymFunctor A B) (C : PrSym.{w}) :
    SymFunctor B C ⥤ SymFunctor A C where
  obj G := { F := i.F ⋙ G.F }
  map α := ⟨Functor.whiskerLeft i.F α.1, haveI := α.2; inferInstance⟩

/-- The comparison functor `Fun^{⊗,L}(T, C) → Fun^{⊗,L}(A, C) × Fun^{⊗,L}(B, C)`. -/
def theta {A B T : PrSym.{w}} (i : SymFunctor A T) (j : SymFunctor B T) (C : PrSym.{w}) :
    SymFunctor T C ⥤ SymFunctor A C × SymFunctor B C :=
  (restrict i C).prod' (restrict j C)

/-- If restriction along `i` and `j` is an equivalence on maximal subgroupoids for every presentably
symmetric monoidal category `C`, so that `T` is a coproduct of `A` and `B`, then it is an equivalence
of categories for every `C`. -/
theorem main :
    ∀ (A B T : PrSym.{w}) (i : SymFunctor A T) (j : SymFunctor B T),
      (∀ C : PrSym.{w}, (theta i j C).core.IsEquivalence) →
      ∀ C : PrSym.{w}, (theta i j C).IsEquivalence := by
  sorry

end OMA.S_mo_476961
