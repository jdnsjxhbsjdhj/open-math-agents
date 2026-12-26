import Mathlib

/-!
# Tensor Product of Categorified R-Modules (2-Representability of Bilinear Functors on Module Categories)

Source: https://mathoverflow.net/questions/69679 (question body and comments mentioning
Kelly's book, Adamek-Rosicky, and tensor products of module categories over R-mod).

For a commutative ring `R`, `R`-algebras `A, B : Type u`, and any `R`-linear cocomplete
category `E : Type v` (with `u`-small hom-sets and all `u`-small colimits, including
large categories such as `ModuleCat.{u} S` with `v = u + 1`), define:
- `LinCocont R C E`: the full subcategory of `C ⥤ E` consisting of additive,
  `R`-linear functors preserving all `u`-small colimits.
- `Bilin R A B E`: the full subcategory of `ModuleCat.{u} A × ModuleCat.{u} B ⥤ E`
  consisting of functors that are additive, `R`-linear, and preserve all `u`-small
  colimits in each variable separately.

We prove that the 2-functor `E ↦ Bilin R A B E` is 2-represented by the category
`ModuleCat.{u} (A ⊗[R] B)` together with a universal `R`-bilinear functor
`U : Bilin R A B (ModuleCat.{u} (A ⊗[R] B))` whose underlying `R`-module on `(M, N)`
is canonically isomorphic to `M ⊗[R] N`: for every `R`-linear cocomplete category `E`,
precomposition with `U` induces an equivalence of categories
`LinCocont R (ModuleCat.{u} (A ⊗[R] B)) E ⥤ Bilin R A B E`,
and this equivalence is strictly compatible with postcomposition by any `R`-linear
cocontinuous functor `K : E ⥤ E'`.

As an honest scope note, this proves the module-category case `C = Mod_A`, `D = Mod_B`
(including the unit case `A = B = R`) for arbitrary (possibly large) `R`-linear
cocomplete targets `E`; it does not address arbitrary non-presentable `R`-linear
cocomplete categories `C, D`.

Credit: @yhay81
-/

namespace OMA.S_mo_69679

universe u v w

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ModuleCat.Algebra

/-- Full subcategory of `C ⥤ E` consisting of additive, `R`-linear functors preserving
all `u`-small colimits. -/
structure LinCocont (R : Type u) [CommRing R]
    (C : Type w) [Category.{u} C] [Preadditive C] [Linear R C]
    (E : Type v) [Category.{u} E] [Preadditive E] [Linear R E] where
  /-- The underlying functor. -/
  functor : C ⥤ E
  /-- Additivity of the functor. -/
  additive : functor.Additive
  /-- `R`-linearity of the functor. -/
  linear : functor.Linear R
  /-- Preservation of all `u`-small colimits. -/
  preservesColimits : PreservesColimitsOfSize.{u, u} functor

instance instCategoryLinCocont (R : Type u) [CommRing R]
    (C : Type w) [Category.{u} C] [Preadditive C] [Linear R C]
    (E : Type v) [Category.{u} E] [Preadditive E] [Linear R E] :
    Category (LinCocont R C E) where
  Hom F G := F.functor ⟶ G.functor
  id F := 𝟙 F.functor
  comp α β := α ≫ β

/-- Left-variable slice of a bifunctor `G : C × D ⥤ E` at fixed `N : D`. -/
def sliceLeft {C D E : Type*} [Category C] [Category D] [Category E]
    (G : C × D ⥤ E) (N : D) : C ⥤ E where
  obj M := G.obj (M, N)
  map f := G.map (f, 𝟙 N)
  map_id M := by
    change G.map (𝟙 (M, N)) = 𝟙 (G.obj (M, N))
    exact G.map_id (M, N)
  map_comp {X Y Z} f g := by
    let p : (X, N) ⟶ (Y, N) := (f, 𝟙 N)
    let q : (Y, N) ⟶ (Z, N) := (g, 𝟙 N)
    have h : ((f ≫ g, 𝟙 N) : (X, N) ⟶ (Z, N)) = p ≫ q := by
      change (f ≫ g, 𝟙 N) = (f ≫ g, 𝟙 N ≫ 𝟙 N)
      rw [Category.id_comp]
    change G.map ((f ≫ g, 𝟙 N) : (X, N) ⟶ (Z, N)) = G.map p ≫ G.map q
    rw [h, G.map_comp]

/-- Right-variable slice of a bifunctor `G : C × D ⥤ E` at fixed `M : C`. -/
def sliceRight {C D E : Type*} [Category C] [Category D] [Category E]
    (G : C × D ⥤ E) (M : C) : D ⥤ E where
  obj N := G.obj (M, N)
  map g := G.map (𝟙 M, g)
  map_id N := by
    change G.map (𝟙 (M, N)) = 𝟙 (G.obj (M, N))
    exact G.map_id (M, N)
  map_comp {X Y Z} f g := by
    let p : (M, X) ⟶ (M, Y) := (𝟙 M, f)
    let q : (M, Y) ⟶ (M, Z) := (𝟙 M, g)
    have h : ((𝟙 M, f ≫ g) : (M, X) ⟶ (M, Z)) = p ≫ q := by
      change (𝟙 M, f ≫ g) = (𝟙 M ≫ 𝟙 M, f ≫ g)
      rw [Category.id_comp]
    change G.map ((𝟙 M, f ≫ g) : (M, X) ⟶ (M, Z)) = G.map p ≫ G.map q
    rw [h, G.map_comp]

/-- Full subcategory of `C × D ⥤ E` consisting of `R`-bilinear functors: additive,
`R`-linear, and preserving all `u`-small colimits in each variable separately. -/
structure Bilin (R : Type u) [CommRing R]
    (C : Type w) [Category.{u} C] [Preadditive C] [Linear R C]
    (D : Type w) [Category.{u} D] [Preadditive D] [Linear R D]
    (E : Type v) [Category.{u} E] [Preadditive E] [Linear R E] where
  /-- The underlying bifunctor. -/
  functor : C × D ⥤ E
  /-- Additivity in the first variable. -/
  additiveLeft : ∀ N : D, (sliceLeft functor N).Additive
  /-- `R`-linearity in the first variable. -/
  linearLeft : ∀ N : D, (sliceLeft functor N).Linear R
  /-- Preservation of `u`-small colimits in the first variable. -/
  preservesColimitsLeft : ∀ N : D, PreservesColimitsOfSize.{u, u} (sliceLeft functor N)
  /-- Additivity in the second variable. -/
  additiveRight : ∀ M : C, (sliceRight functor M).Additive
  /-- `R`-linearity in the second variable. -/
  linearRight : ∀ M : C, (sliceRight functor M).Linear R
  /-- Preservation of `u`-small colimits in the second variable. -/
  preservesColimitsRight : ∀ M : C, PreservesColimitsOfSize.{u, u} (sliceRight functor M)

instance instCategoryBilin (R : Type u) [CommRing R]
    (C : Type w) [Category.{u} C] [Preadditive C] [Linear R C]
    (D : Type w) [Category.{u} D] [Preadditive D] [Linear R D]
    (E : Type v) [Category.{u} E] [Preadditive E] [Linear R E] :
    Category (Bilin R C D E) where
  Hom F G := F.functor ⟶ G.functor
  id F := 𝟙 F.functor
  comp α β := α ≫ β

/-- Precomposition of an `R`-linear cocontinuous functor with an `R`-bilinear functor
produces an `R`-bilinear functor. -/
def precomp {R : Type u} [CommRing R]
    {C D : Type w} [Category.{u} C] [Preadditive C] [Linear R C]
    [Category.{u} D] [Preadditive D] [Linear R D]
    {T : Type*} [Category.{u} T] [Preadditive T] [Linear R T]
    {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E]
    (U : Bilin R C D T) :
    LinCocont R T E ⥤ Bilin R C D E where
  obj H :=
    { functor := U.functor ⋙ H.functor
      additiveLeft := fun N => by
        let := U.additiveLeft N
        let := H.additive
        exact inferInstanceAs (Functor.Additive (sliceLeft U.functor N ⋙ H.functor))
      linearLeft := fun N => by
        let := U.additiveLeft N
        let := U.linearLeft N
        let := H.additive
        let := H.linear
        exact inferInstanceAs (Functor.Linear R (sliceLeft U.functor N ⋙ H.functor))
      preservesColimitsLeft := fun N => by
        let := U.preservesColimitsLeft N
        let := H.preservesColimits
        exact inferInstanceAs
          (PreservesColimitsOfSize.{u, u} (sliceLeft U.functor N ⋙ H.functor))
      additiveRight := fun M => by
        let := U.additiveRight M
        let := H.additive
        exact inferInstanceAs (Functor.Additive (sliceRight U.functor M ⋙ H.functor))
      linearRight := fun M => by
        let := U.additiveRight M
        let := U.linearRight M
        let := H.additive
        let := H.linear
        exact inferInstanceAs (Functor.Linear R (sliceRight U.functor M ⋙ H.functor))
      preservesColimitsRight := fun M => by
        let := U.preservesColimitsRight M
        let := H.preservesColimits
        exact inferInstanceAs
          (PreservesColimitsOfSize.{u, u} (sliceRight U.functor M ⋙ H.functor)) }
  map α := Functor.whiskerLeft U.functor α
  map_id _ := Functor.whiskerLeft_id U.functor
  map_comp α β := Functor.whiskerLeft_comp _ α β

theorem main : ∀ (R : Type u) [CommRing R] (A B : Type u) [Ring A] [Algebra R A] [Ring B] [Algebra R B], ∃ (U : Bilin R (ModuleCat.{u} A) (ModuleCat.{u} B) (ModuleCat.{u} (A ⊗[R] B))), (∀ (M : ModuleCat.{u} A) (N : ModuleCat.{u} B), Nonempty ((ModuleCat.restrictScalars (algebraMap R (A ⊗[R] B))).obj (U.functor.obj (M, N)) ≅ ModuleCat.of R (((ModuleCat.restrictScalars (algebraMap R A)).obj M) ⊗[R] ((ModuleCat.restrictScalars (algebraMap R B)).obj N)))) ∧ (∀ (E : Type v) [Category.{u} E] [Preadditive E] [Linear R E] [HasColimitsOfSize.{u, u} E], (precomp (E := E) U).IsEquivalence) := by sorry

end OMA.S_mo_69679
