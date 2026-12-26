import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Functor of points of a tensor triangulated category

Source: https://mathoverflow.net/questions/201379

Given a small rigid idempotent-complete tensor triangulated category `T` (in the sense of
Balmer) and a commutative ring `R`, an `R`-point of `T` is a tensor triangulated functor from
`T` to the bounded derived category of perfect `R`-modules inside
`DerivedCategory (ModuleCat.{0} R)`.

The question asks about the faithfulness of the contravariant functor
`⊗ΔCat ⟶ PSh_Sets(CRings)` sending `T` to the presheaf `R ↦ {R-points of T} / ≅`.
Here `main` states the faithfulness of this functor on morphisms of tensor triangulated
categories (up to natural isomorphism).
-/

open CategoryTheory MonoidalCategory Limits Pretriangulated

namespace OMA.S_mo_201379

/-- The standard derived category instance on `ModuleCat.{0} R`. -/
noncomputable instance stdDerivedCategory (R : Type) [CommRing R] :
    HasDerivedCategory (ModuleCat.{0} R) :=
  HasDerivedCategory.standard (ModuleCat.{0} R)

/-- A small rigid idempotent-complete tensor triangulated category (symmetric monoidal
triangulated category whose left and right tensoring functors are triangulated). -/
structure TensorTriangulatedCat where
  Obj : Type
  [cat : Category.{0} Obj]
  [preadditive : Preadditive Obj]
  [hasZero : HasZeroObject Obj]
  [hasBiproducts : HasBinaryBiproducts Obj]
  [hasShift : HasShift Obj ℤ]
  [shiftAdditive : ∀ n : ℤ, (shiftFunctor Obj n).Additive]
  [pretriangulated : Pretriangulated Obj]
  [triangulated : IsTriangulated Obj]
  [monoidal : MonoidalCategory Obj]
  [symmetric : SymmetricCategory Obj]
  [monoidalPreadditive : MonoidalPreadditive Obj]
  [rigid : RigidCategory Obj]
  [idempotentComplete : IsIdempotentComplete Obj]
  [tensorLeftCommShift : ∀ X : Obj, (MonoidalCategory.tensorLeft X).CommShift ℤ]
  [tensorLeftTriangulated : ∀ X : Obj, (MonoidalCategory.tensorLeft X).IsTriangulated]
  [tensorRightCommShift : ∀ X : Obj, (MonoidalCategory.tensorRight X).CommShift ℤ]
  [tensorRightTriangulated : ∀ X : Obj, (MonoidalCategory.tensorRight X).IsTriangulated]

instance instCat (T : TensorTriangulatedCat) : Category.{0} T.Obj := T.cat
instance instPreadd (T : TensorTriangulatedCat) : Preadditive T.Obj := T.preadditive
instance instZero (T : TensorTriangulatedCat) : HasZeroObject T.Obj := T.hasZero
instance instBiprod (T : TensorTriangulatedCat) : HasBinaryBiproducts T.Obj := T.hasBiproducts
instance instShift (T : TensorTriangulatedCat) : HasShift T.Obj ℤ := T.hasShift
instance instShiftAdd (T : TensorTriangulatedCat) (n : ℤ) :
    (shiftFunctor T.Obj n).Additive := T.shiftAdditive n
instance instPretriang (T : TensorTriangulatedCat) : Pretriangulated T.Obj := T.pretriangulated
instance instTriang (T : TensorTriangulatedCat) : IsTriangulated T.Obj := T.triangulated
instance instMonoidal (T : TensorTriangulatedCat) : MonoidalCategory T.Obj := T.monoidal
instance instSymmetric (T : TensorTriangulatedCat) : SymmetricCategory T.Obj := T.symmetric
instance instMonPreadd (T : TensorTriangulatedCat) :
    MonoidalPreadditive T.Obj := T.monoidalPreadditive
instance instRigid (T : TensorTriangulatedCat) : RigidCategory T.Obj := T.rigid
instance instIdemp (T : TensorTriangulatedCat) :
    IsIdempotentComplete T.Obj := T.idempotentComplete
instance instTensorLeftCS (T : TensorTriangulatedCat) (X : T.Obj) :
    (MonoidalCategory.tensorLeft X).CommShift ℤ := T.tensorLeftCommShift X
instance instTensorLeftTri (T : TensorTriangulatedCat) (X : T.Obj) :
    (MonoidalCategory.tensorLeft X).IsTriangulated := T.tensorLeftTriangulated X
instance instTensorRightCS (T : TensorTriangulatedCat) (X : T.Obj) :
    (MonoidalCategory.tensorRight X).CommShift ℤ := T.tensorRightCommShift X
instance instTensorRightTri (T : TensorTriangulatedCat) (X : T.Obj) :
    (MonoidalCategory.tensorRight X).IsTriangulated := T.tensorRightTriangulated X

/-- A symmetric monoidal triangulated functor between tensor triangulated categories. -/
structure TTFunctor (T₁ T₂ : TensorTriangulatedCat) where
  functor : T₁.Obj ⥤ T₂.Obj
  [additive : functor.Additive]
  [commShift : functor.CommShift ℤ]
  [triangulated : functor.IsTriangulated]
  [monoidal : functor.Monoidal]
  [braided : functor.Braided]

/-- A bounded cochain complex of finitely generated projective `R`-modules. -/
def IsPerfectComplex (R : Type) [CommRing R]
    (K : CochainComplex (ModuleCat.{0} R) ℤ) : Prop :=
  (∃ a b : ℤ, ∀ n : ℤ, (n < a ∨ b < n) → IsZero (K.X n)) ∧
    ∀ n : ℤ, Module.Finite R (K.X n) ∧ Module.Projective R (K.X n)

/-- An `R`-point of a tensor triangulated category `T`: a triangulated functor
`T ⥤ DerivedCategory (ModuleCat.{0} R)` landing in bounded perfect `R`-complexes
and preserving the tensor unit and derived tensor product of perfect complexes. -/
structure RPoint (T : TensorTriangulatedCat) (R : Type) [CommRing R] where
  functor : T.Obj ⥤ DerivedCategory (ModuleCat.{0} R)
  [commShift : functor.CommShift ℤ]
  [triangulated : functor.IsTriangulated]
  perfect : ∀ X : T.Obj, ∃ K : CochainComplex (ModuleCat.{0} R) ℤ,
    IsPerfectComplex R K ∧ Nonempty (functor.obj X ≅ DerivedCategory.Q.obj K)
  preservesUnit : Nonempty (functor.obj (𝟙_ T.Obj) ≅
    (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R))
  preservesTensor : ∀ (X Y : T.Obj) (KX KY : CochainComplex (ModuleCat.{0} R) ℤ),
    IsPerfectComplex R KX → IsPerfectComplex R KY →
    Nonempty (functor.obj X ≅ DerivedCategory.Q.obj KX) →
    Nonempty (functor.obj Y ≅ DerivedCategory.Q.obj KY) →
    Nonempty (functor.obj (X ⊗ Y) ≅ DerivedCategory.Q.obj (KX.tensorObj KY))

/-- Faithfulness of the functor of points `⊗ΔCat ⟶ PSh_Sets(CRings)` sending a tensor
triangulated category `T` to its presheaf of `R`-points `R ↦ RPoint T R / ≅`. -/
theorem main :
    ∀ (T₁ T₂ : TensorTriangulatedCat) (F G : TTFunctor T₁ T₂),
      (∀ (R : Type) [CommRing R] (P : RPoint T₂ R),
        Nonempty (F.functor ⋙ P.functor ≅ G.functor ⋙ P.functor)) →
      Nonempty (F.functor ≅ G.functor) := by
  sorry

end OMA.S_mo_201379
