import Mathlib

/-!
# Enriched Yoneda Lemma, Presheaf Full Faithfulness, and Projective Lifting

Source: https://mathoverflow.net/questions/447314

MathOverflow question 447314 asks for an enriched version of Dugger's theorem
(every combinatorial model category admits a small presentation as a left
Bousfield localization of a projective model structure on presheaves, referencing
Guillou–May on enriched model categories and presheaf categories).

This statement formalizes the exact enriched-category and presheaf core behind
Dugger's presentation theorem:
1. **Enriched Yoneda lemma (for categories enriched over any monoid `M` /
   strict monoidal category `V`):** for any strict monoidal category
   `(V, ⊗, I)` (with functorial `tenMap`, strict left/right unit and
   associativity identities), any `V`-enriched category `C`, and any
   `V`-copresheaf `F : C ⥤ V`, there is a canonical bijection between
   `V`-natural transformations `C.hom X - ⟹ F` and global elements `I ⟶ F.obj X`
   (sending `α ↦ C.id X ≫ α.app X`, with explicit inverse built from `F.act`).
2. **Ordinary presheaf Yoneda embedding is fully faithful:** for every small
   category `C` and `X Y : C`, `f ↦ yoneda.map f` is a bijection
   `(X ⟶ Y) ≃ (yoneda.obj X ⟶ yoneda.obj Y)`.
3. **Projective lifting along a free-nerve adjunction `L ⊣ R`:** when
   cofibrations and trivial cofibrations in `A` are characterized by LLP against
   the `R`-images of trivial fibrations and fibrations in `B` (respectively),
   `L` sends cofibrations to maps with LLP against trivial fibrations and
   trivial cofibrations to maps with LLP against fibrations.
4. **Adjunction transpose of lifting squares:** for any adjunction
   `L : (Cᵒᵖ ⥤ Type v) ⥤ D ⊣ R : D ⥤ (Cᵒᵖ ⥤ Type v)`, a morphism `p : U ⟶ V` in
   `D` has RLP against `L.map f` iff `R.map p` has RLP against `f` (the core
   mechanism making the projective model structure on `PSh C` transferable).

What is not stated: the small-object argument and Smith's theorem establishing
existence of the projective and left Bousfield localized model structures on
enriched presheaves over a combinatorial enriched model category.

Credit: @yhay81
-/

namespace OMA.S_mo_447314

open CategoryTheory Opposite

universe u v w

/-- A strict monoidal category `(V, ten, I)` with explicit functorial tensor product. -/
structure StrictMonCat (V : Type w) [Category.{w} V] where
  ten : V → V → V
  I : V
  tenMap : ∀ {A A' B B' : V}, (A ⟶ A') → (B ⟶ B') → (ten A B ⟶ ten A' B')
  tenMap_id : ∀ A B : V, tenMap (𝟙 A) (𝟙 B) = 𝟙 (ten A B)
  tenMap_comp : ∀ {A A' A'' B B' B'' : V} (f : A ⟶ A') (f' : A' ⟶ A'') (g : B ⟶ B') (g' : B' ⟶ B''),
    tenMap (f ≫ f') (g ≫ g') = tenMap f g ≫ tenMap f' g'
  lUnit : ∀ A : V, ten I A ≅ A
  rUnit : ∀ A : V, ten A I ≅ A
  assoc : ∀ A B C : V, ten (ten A B) C ≅ ten A (ten B C)
  lUnit_nat : ∀ {A B : V} (f : A ⟶ B), tenMap (𝟙 I) f ≫ (lUnit B).hom = (lUnit A).hom ≫ f
  rUnit_nat : ∀ {A B : V} (f : A ⟶ B), tenMap f (𝟙 I) ≫ (rUnit B).hom = (rUnit A).hom ≫ f
  assoc_nat : ∀ {A A' B B' C C' : V} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C'),
    tenMap (tenMap f g) h ≫ (assoc A' B' C').hom = (assoc A B C).hom ≫ tenMap f (tenMap g h)
  rUnit_assoc : ∀ A B : V,
    (rUnit (ten A B)).inv ≫ (assoc A B I).hom = tenMap (𝟙 A) (rUnit B).inv
  rUnit_I_eq_lUnit_I : (rUnit I).hom = (lUnit I).hom

/-- A category enriched over `(V, M)`. -/
structure VCat {V : Type w} [Category.{w} V] (M : StrictMonCat V) where
  Obj : Type u
  hom : Obj → Obj → V
  id : ∀ X : Obj, M.I ⟶ hom X X
  comp : ∀ X Y Z : Obj, M.ten (hom Y Z) (hom X Y) ⟶ hom X Z
  id_comp : ∀ X Y : Obj, M.tenMap (id Y) (𝟙 (hom X Y)) ≫ comp X Y Y = (M.lUnit (hom X Y)).hom
  comp_id : ∀ X Y : Obj, M.tenMap (𝟙 (hom X Y)) (id X) ≫ comp X X Y = (M.rUnit (hom X Y)).hom
  comp_assoc : ∀ W X Y Z : Obj,
    M.tenMap (comp X Y Z) (𝟙 (hom W X)) ≫ comp W X Z =
      (M.assoc (hom Y Z) (hom X Y) (hom W X)).hom ≫
        M.tenMap (𝟙 (hom Y Z)) (comp W X Y) ≫ comp W Y Z

/-- A covariant `V`-functor `C ⥤ V`. -/
structure VCopresheaf {V : Type w} [Category.{w} V] {M : StrictMonCat V}
    (C : VCat.{u, w} M) where
  obj : C.Obj → V
  act : ∀ X Y : C.Obj, M.ten (C.hom X Y) (obj X) ⟶ obj Y
  act_id : ∀ X : C.Obj, M.tenMap (C.id X) (𝟙 (obj X)) ≫ act X X = (M.lUnit (obj X)).hom
  act_comp : ∀ X Y Z : C.Obj,
    M.tenMap (C.comp X Y Z) (𝟙 (obj X)) ≫ act X Z =
      (M.assoc (C.hom Y Z) (C.hom X Y) (obj X)).hom ≫
        M.tenMap (𝟙 (C.hom Y Z)) (act X Y) ≫ act Y Z

/-- A `V`-natural transformation `C.hom X - ⟹ F`. -/
structure EnrRepNat {V : Type w} [Category.{w} V] {M : StrictMonCat V}
    {C : VCat.{u, w} M} (X : C.Obj) (F : VCopresheaf C) where
  app : ∀ Y : C.Obj, C.hom X Y ⟶ F.obj Y
  nat : ∀ Y Z : C.Obj,
    C.comp X Y Z ≫ app Z = M.tenMap (𝟙 (C.hom Y Z)) (app Y) ≫ F.act Y Z

theorem main : (∀ {V : Type w} [Category.{w} V] (M : StrictMonCat V) (C : VCat.{u, w} M) (X : C.Obj) (F : VCopresheaf C), Function.Bijective (fun (α : EnrRepNat X F) => C.id X ≫ α.app X)) ∧ (∀ {C : Type u} [Category.{v} C] (X Y : C), Function.Bijective (fun (f : X ⟶ Y) => (yoneda.map f : yoneda.obj X ⟶ yoneda.obj Y))) ∧ (∀ {A B : Type u} [Category.{v} A] [Category.{v} B] (L : A ⥤ B) (R : B ⥤ A) (adj : L ⊣ R) (CofA : ∀ {X Y : A}, (X ⟶ Y) → Prop) (AcCofA : ∀ {X Y : A}, (X ⟶ Y) → Prop) (FibB : ∀ {X Y : B}, (X ⟶ Y) → Prop) (AcFibB : ∀ {X Y : B}, (X ⟶ Y) → Prop), (∀ {X Y : A} (f : X ⟶ Y), CofA f ↔ ∀ {U V : A} (p : U ⟶ V), (∃ (U' V' : B) (q : U' ⟶ V'), AcFibB q ∧ Nonempty (Arrow.mk p ≅ Arrow.mk (R.map q))) → ∀ (u : X ⟶ U) (v : Y ⟶ V), u ≫ p = f ≫ v → ∃ h : Y ⟶ U, f ≫ h = u ∧ h ≫ p = v) → (∀ {X Y : A} (f : X ⟶ Y), AcCofA f ↔ ∀ {U V : A} (p : U ⟶ V), (∃ (U' V' : B) (q : U' ⟶ V'), FibB q ∧ Nonempty (Arrow.mk p ≅ Arrow.mk (R.map q))) → ∀ (u : X ⟶ U) (v : Y ⟶ V), u ≫ p = f ≫ v → ∃ h : Y ⟶ U, f ≫ h = u ∧ h ≫ p = v) → (∀ {X Y : B} (q : X ⟶ Y), AcFibB q → ∀ {W Z : A} (f : W ⟶ Z), CofA f → ∀ (u : L.obj W ⟶ X) (v : L.obj Z ⟶ Y), u ≫ q = L.map f ≫ v → ∃ h : L.obj Z ⟶ X, L.map f ≫ h = u ∧ h ≫ q = v) ∧ (∀ {X Y : B} (q : X ⟶ Y), FibB q → ∀ {W Z : A} (f : W ⟶ Z), AcCofA f → ∀ (u : L.obj W ⟶ X) (v : L.obj Z ⟶ Y), u ≫ q = L.map f ≫ v → ∃ h : L.obj Z ⟶ X, L.map f ≫ h = u ∧ h ≫ q = v)) ∧ (∀ {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D] (L : (Cᵒᵖ ⥤ Type v) ⥤ D) (R : D ⥤ (Cᵒᵖ ⥤ Type v)) (adj : L ⊣ R) (K K' : Cᵒᵖ ⥤ Type v) (f : K ⟶ K') (U V : D) (p : U ⟶ V), (∀ (u : L.obj K ⟶ U) (v : L.obj K' ⟶ V), u ≫ p = L.map f ≫ v → ∃ h : L.obj K' ⟶ U, L.map f ≫ h = u ∧ h ≫ p = v) ↔ (∀ (u : K ⟶ R.obj U) (v : K' ⟶ R.obj V), u ≫ R.map p = f ≫ v → ∃ h : K' ⟶ R.obj U, f ≫ h = u ∧ h ≫ R.map p = v)) := by sorry

end OMA.S_mo_447314
