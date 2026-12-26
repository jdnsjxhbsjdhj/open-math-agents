import Mathlib

/-!
# One-Hom-Class Definition of a Category, Functors, and Natural Transformations

Source: https://mathoverflow.net/questions/420005

MathOverflow question 420005 works with the one-hom-class (single-sorted arrow)
definition of a category: a class of objects `Ob`, a single class of morphisms
`Hom`, source/target maps `src, tgt : Hom → Ob`, an identity map `id : Ob → Hom`,
and partial composition on composable pairs `(f, g)` with `tgt f = src g`,
together with functors `(F₀ : Ob → Ob, F₁ : Hom → Hom)` and natural
transformations `α : Ob → Hom` satisfying coherence equations.

This statement formalizes:
1. The exact equivalence (bijection) between `OneHomCat.{u, v}` structures and
   Mathlib `CategoryTheory.Category.{v, u}` structures on a fixed object type `Ob`.
2. Equivalence of `OneHomFunctor C D` (pairs `(F₀, F₁)`) with `C ⥤ D` (functor
   extensionality, identity, composition).
3. Equivalence of `OneHomNatTrans F G` (functions `α : Ob → Hom`) with natural
   transformations `F ⟶ G`, plus vertical composition, horizontal composition,
   and the Godement interchange law.

What is not stated: the recursive `n`-dimensional bicategory / coherence
question beyond ordinary 1-categories.

Credit: @yhay81
-/

namespace OMA.S_mo_420005

open CategoryTheory

universe u v

/-- One-hom-class (single-sorted arrow) presentation of a category on `Ob`. -/
structure OneHomCat (Ob : Type u) where
  Hom : Type (max u v)
  src : Hom → Ob
  tgt : Hom → Ob
  id : Ob → Hom
  comp : ∀ (f g : Hom), tgt f = src g → Hom
  src_id : ∀ X, src (id X) = X
  tgt_id : ∀ X, tgt (id X) = X
  src_comp : ∀ f g h, src (comp f g h) = src f
  tgt_comp : ∀ f g h, tgt (comp f g h) = tgt g
  id_comp : ∀ f, comp (id (src f)) f (tgt_id (src f)) = f
  comp_id : ∀ f, comp f (id (tgt f)) (src_id (tgt f)).symm = f
  assoc : ∀ f g k (h1 : tgt f = src g) (h2 : tgt g = src k),
    comp (comp f g h1) k ((tgt_comp f g h1).trans h2) =
      comp f (comp g k h2) (h1.trans (src_comp g k h2).symm)

/-- A functor in the one-hom-class presentation: a pair `(F₀, F₁)`. -/
structure OneHomFunctor {ObC ObD : Type u}
    (C : OneHomCat.{u, v} ObC) (D : OneHomCat.{u, v} ObD) where
  F0 : ObC → ObD
  F1 : C.Hom → D.Hom
  map_src : ∀ f, D.src (F1 f) = F0 (C.src f)
  map_tgt : ∀ f, D.tgt (F1 f) = F0 (C.tgt f)
  map_id : ∀ X, F1 (C.id X) = D.id (F0 X)
  map_comp : ∀ f g (h : C.tgt f = C.src g),
    F1 (C.comp f g h) = D.comp (F1 f) (F1 g) ((map_tgt f).trans ((congrArg F0 h).trans (map_src g).symm))

/-- Identity one-hom functor. -/
def OneHomFunctor.id {Ob : Type u} (C : OneHomCat.{u, v} Ob) : OneHomFunctor C C where
  F0 x := x
  F1 f := f
  map_src _ := rfl
  map_tgt _ := rfl
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- Composition of one-hom functors. -/
def OneHomFunctor.comp {ObC ObD ObE : Type u}
    {C : OneHomCat.{u, v} ObC} {D : OneHomCat.{u, v} ObD} {E : OneHomCat.{u, v} ObE}
    (F : OneHomFunctor C D) (G : OneHomFunctor D E) : OneHomFunctor C E where
  F0 x := G.F0 (F.F0 x)
  F1 f := G.F1 (F.F1 f)
  map_src f := (G.map_src (F.F1 f)).trans (congrArg G.F0 (F.map_src f))
  map_tgt f := (G.map_tgt (F.F1 f)).trans (congrArg G.F0 (F.map_tgt f))
  map_id X := (congrArg G.F1 (F.map_id X)).trans (G.map_id (F.F0 X))
  map_comp f g h := (congrArg G.F1 (F.map_comp f g h)).trans (G.map_comp _ _ _)

/-- A natural transformation in the one-hom-class presentation: `α : Ob_C → Hom_D`. -/
structure OneHomNatTrans {ObC ObD : Type u}
    {C : OneHomCat.{u, v} ObC} {D : OneHomCat.{u, v} ObD}
    (F G : OneHomFunctor C D) where
  app : ObC → D.Hom
  app_src : ∀ X, D.src (app X) = F.F0 X
  app_tgt : ∀ X, D.tgt (app X) = G.F0 X
  nat : ∀ f,
    D.comp (F.F1 f) (app (C.tgt f)) ((F.map_tgt f).trans (app_src (C.tgt f)).symm) =
      D.comp (app (C.src f)) (G.F1 f) ((app_tgt (C.src f)).trans (G.map_src f).symm)

/-- Convert a one-hom-class category into a Mathlib `Category`. -/
def toCategory {Ob : Type u} (C : OneHomCat.{u, v} Ob) :
    CategoryTheory.Category.{max u v, u} Ob where
  Hom X Y := { f : C.Hom // C.src f = X ∧ C.tgt f = Y }
  id X := ⟨C.id X, C.src_id X, C.tgt_id X⟩
  comp f g := ⟨C.comp f.1 g.1 (f.2.2.trans g.2.1.symm),
    (C.src_comp _ _ _).trans f.2.1, (C.tgt_comp _ _ _).trans g.2.2⟩
  id_comp f := Subtype.ext (by
    rcases f with ⟨f, hf1, _⟩
    subst hf1
    exact C.id_comp f)
  comp_id f := Subtype.ext (by
    rcases f with ⟨f, _, hf2⟩
    subst hf2
    exact C.comp_id f)
  assoc f g k := Subtype.ext (C.assoc f.1 g.1 k.1 (f.2.2.trans g.2.1.symm) (g.2.2.trans k.2.1.symm))

/-- Convert a Mathlib `Category` into a one-hom-class category. -/
def ofCategory (Ob : Type u) [CategoryTheory.Category.{max u v, u} Ob] :
    OneHomCat.{u, v} Ob where
  Hom := Σ (X Y : Ob), X ⟶ Y
  src p := p.1
  tgt p := p.2.1
  id X := ⟨X, X, CategoryTheory.CategoryStruct.id X⟩
  comp f g h := ⟨f.1, g.2.1, CategoryTheory.CategoryStruct.comp f.2.2 (CategoryTheory.eqToHom h ≫ g.2.2)⟩
  src_id _ := rfl
  tgt_id _ := rfl
  src_comp _ _ _ := rfl
  tgt_comp _ _ _ := rfl
  id_comp f := by
    rcases f with ⟨X, Y, f⟩
    dsimp only
    rw [CategoryTheory.eqToHom_refl, CategoryTheory.Category.id_comp, CategoryTheory.Category.id_comp]
  comp_id f := by
    rcases f with ⟨X, Y, f⟩
    dsimp only
    rw [CategoryTheory.eqToHom_refl, CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
  assoc f g k h1 h2 := by
    rcases f with ⟨X, Y, f⟩
    rcases g with ⟨Y', Z, g⟩
    rcases k with ⟨Z', W, k⟩
    dsimp only at h1 h2 ⊢
    subst h1; subst h2
    simp only [CategoryTheory.eqToHom_refl, CategoryTheory.Category.id_comp, CategoryTheory.Category.assoc]

/-- Vertical composition of one-hom natural transformations. -/
def OneHomNatTrans.vcomp {ObC ObD : Type u}
    {C : OneHomCat.{u, v} ObC} {D : OneHomCat.{u, v} ObD}
    {F G H : OneHomFunctor C D}
    (α : OneHomNatTrans F G) (β : OneHomNatTrans G H) : OneHomNatTrans F H where
  app X := D.comp (α.app X) (β.app X) ((α.app_tgt X).trans (β.app_src X).symm)
  app_src X := (D.src_comp _ _ _).trans (α.app_src X)
  app_tgt X := (D.tgt_comp _ _ _).trans (β.app_tgt X)
  nat f := by
    calc D.comp (F.F1 f) (D.comp (α.app (C.tgt f)) (β.app (C.tgt f)) _) _
        = D.comp (D.comp (F.F1 f) (α.app (C.tgt f)) _) (β.app (C.tgt f)) _ := (D.assoc _ _ _ _ _).symm
      _ = D.comp (D.comp (α.app (C.src f)) (G.F1 f) _) (β.app (C.tgt f)) _ := by congr 1; exact α.nat f
      _ = D.comp (α.app (C.src f)) (D.comp (G.F1 f) (β.app (C.tgt f)) _) _ := D.assoc _ _ _ _ _
      _ = D.comp (α.app (C.src f)) (D.comp (β.app (C.src f)) (H.F1 f) _) _ := by congr 1; exact β.nat f
      _ = D.comp (D.comp (α.app (C.src f)) (β.app (C.src f)) _) (H.F1 f) _ := (D.assoc _ _ _ _ _).symm

/-- Horizontal composition of one-hom natural transformations. -/
def OneHomNatTrans.hcomp {ObC ObD ObE : Type u}
    {C : OneHomCat.{u, v} ObC} {D : OneHomCat.{u, v} ObD} {E : OneHomCat.{u, v} ObE}
    {F₁ G₁ : OneHomFunctor C D} {F₂ G₂ : OneHomFunctor D E}
    (α : OneHomNatTrans F₁ G₁) (β : OneHomNatTrans F₂ G₂) :
    OneHomNatTrans (F₁.comp F₂) (G₁.comp G₂) where
  app X := E.comp (F₂.F1 (α.app X)) (β.app (G₁.F0 X))
    ((F₂.map_tgt _).trans ((congrArg F₂.F0 (α.app_tgt X)).trans (β.app_src _).symm))
  app_src X := (E.src_comp _ _ _).trans ((F₂.map_src _).trans (congrArg F₂.F0 (α.app_src X)))
  app_tgt X := (E.tgt_comp _ _ _).trans (β.app_tgt _)
  nat f := by
    have h1 := β.nat (α.app (C.src f))
    have h2 := congrArg F₂.F1 (α.nat f)
    have h3 := β.nat (G₁.F1 f)
    rw [F₂.map_comp, F₂.map_comp] at h2
    have p_tgt : E.tgt (F₂.F1 (G₁.F1 f)) = E.src (β.app (G₁.F0 (C.tgt f))) :=
      (F₂.map_tgt _).trans ((congrArg F₂.F0 (G₁.map_tgt f)).trans (β.app_src _).symm)
    have p_src : E.tgt (β.app (G₁.F0 (C.src f))) = E.src (G₂.F1 (G₁.F1 f)) :=
      (β.app_tgt _).trans ((congrArg G₂.F0 (G₁.map_src f)).symm.trans (G₂.map_src _).symm)
    have h3' : E.comp (F₂.F1 (G₁.F1 f)) (β.app (G₁.F0 (C.tgt f))) p_tgt =
        E.comp (β.app (G₁.F0 (C.src f))) (G₂.F1 (G₁.F1 f)) p_src := by
      have ht : D.tgt (G₁.F1 f) = G₁.F0 (C.tgt f) := G₁.map_tgt f
      have hs : D.src (G₁.F1 f) = G₁.F0 (C.src f) := G₁.map_src f
      have haux : ∀ (y₁ y₂ : ObD) (h₁ : y₁ = G₁.F0 (C.tgt f)) (h₂ : y₂ = G₁.F0 (C.src f))
          (q₁ : E.tgt (F₂.F1 (G₁.F1 f)) = E.src (β.app y₁))
          (q₂ : E.tgt (β.app y₂) = E.src (G₂.F1 (G₁.F1 f))),
          E.comp (F₂.F1 (G₁.F1 f)) (β.app y₁) q₁ =
            E.comp (β.app y₂) (G₂.F1 (G₁.F1 f)) q₂ →
          E.comp (F₂.F1 (G₁.F1 f)) (β.app (G₁.F0 (C.tgt f))) (by rw [← h₁]; exact q₁) =
            E.comp (β.app (G₁.F0 (C.src f))) (G₂.F1 (G₁.F1 f)) (by rw [← h₂]; exact q₂) := by
        rintro y₁ y₂ rfl rfl _ _ hh; exact hh
      exact haux _ _ ht hs _ _ h3
    calc E.comp (F₂.F1 (F₁.F1 f)) (E.comp (F₂.F1 (α.app (C.tgt f))) (β.app (G₁.F0 (C.tgt f))) _) _
        = E.comp (E.comp (F₂.F1 (F₁.F1 f)) (F₂.F1 (α.app (C.tgt f))) _) (β.app (G₁.F0 (C.tgt f))) _ :=
          (E.assoc _ _ _ _ _).symm
      _ = E.comp (E.comp (F₂.F1 (α.app (C.src f))) (F₂.F1 (G₁.F1 f)) _) (β.app (G₁.F0 (C.tgt f))) _ := by
          congr 1
      _ = E.comp (F₂.F1 (α.app (C.src f))) (E.comp (F₂.F1 (G₁.F1 f)) (β.app (G₁.F0 (C.tgt f))) p_tgt) _ :=
          E.assoc _ _ _ _ _
      _ = E.comp (F₂.F1 (α.app (C.src f))) (E.comp (β.app (G₁.F0 (C.src f))) (G₂.F1 (G₁.F1 f)) p_src) _ := by
          let s1 : { m : E.Hom // E.tgt (F₂.F1 (α.app (C.src f))) = E.src m } :=
            ⟨E.comp (F₂.F1 (G₁.F1 f)) (β.app (G₁.F0 (C.tgt f))) p_tgt,
              ((E.src_comp _ _ _).trans ((F₂.map_src _).trans ((congrArg F₂.F0 ((G₁.map_src f).trans (α.app_tgt _).symm)).trans (F₂.map_tgt _).symm))).symm⟩
          let s2 : { m : E.Hom // E.tgt (F₂.F1 (α.app (C.src f))) = E.src m } :=
            ⟨E.comp (β.app (G₁.F0 (C.src f))) (G₂.F1 (G₁.F1 f)) p_src,
              ((E.src_comp _ _ _).trans ((β.app_src _).trans ((congrArg F₂.F0 (α.app_tgt _).symm).trans (F₂.map_tgt _).symm))).symm⟩
          exact congrArg (fun k : { m : E.Hom // E.tgt (F₂.F1 (α.app (C.src f))) = E.src m } =>
            E.comp (F₂.F1 (α.app (C.src f))) k.1 k.2) (Subtype.ext (a1 := s1) (a2 := s2) h3')
      _ = E.comp (E.comp (F₂.F1 (α.app (C.src f))) (β.app (G₁.F0 (C.src f))) _) (G₂.F1 (G₁.F1 f)) _ :=
          (E.assoc _ _ _ _ _).symm

theorem main : (∀ {ObC ObD : Type u} (C : OneHomCat.{u, v} ObC) (D : OneHomCat.{u, v} ObD), letI := toCategory C; letI := toCategory D; Nonempty (OneHomFunctor C D ≃ (ObC ⥤ ObD))) ∧ (∀ {ObC ObD : Type u} {C : OneHomCat.{u, v} ObC} {D : OneHomCat.{u, v} ObD} (F G : OneHomFunctor C D), letI := toCategory C; letI := toCategory D; Nonempty (OneHomNatTrans F G ≃ ((⟨F.F0, fun {X Y} f => ⟨F.F1 f.1, (F.map_src _).trans (congrArg F.F0 f.2.1), (F.map_tgt _).trans (congrArg F.F0 f.2.2)⟩, fun X => Subtype.ext (F.map_id X), fun f g => Subtype.ext (F.map_comp f.1 g.1 _)⟩ : ObC ⥤ ObD) ⟶ (⟨G.F0, fun {X Y} f => ⟨G.F1 f.1, (G.map_src _).trans (congrArg G.F0 f.2.1), (G.map_tgt _).trans (congrArg G.F0 f.2.2)⟩, fun X => Subtype.ext (G.map_id X), fun f g => Subtype.ext (G.map_comp f.1 g.1 _)⟩ : ObC ⥤ ObD)))) ∧ (∀ {ObC ObD ObE : Type u} {C : OneHomCat.{u, v} ObC} {D : OneHomCat.{u, v} ObD} {E : OneHomCat.{u, v} ObE} {F₁ G₁ H₁ : OneHomFunctor C D} {F₂ G₂ H₂ : OneHomFunctor D E} (α₁ : OneHomNatTrans F₁ G₁) (β₁ : OneHomNatTrans G₁ H₁) (α₂ : OneHomNatTrans F₂ G₂) (β₂ : OneHomNatTrans G₂ H₂), (α₁.vcomp β₁).hcomp (α₂.vcomp β₂) = (α₁.hcomp α₂).vcomp (β₁.hcomp β₂)) ∧ (∀ (Ob : Type u) (inst : CategoryTheory.Category.{max u v, u} Ob) (X Y : Ob), Nonempty (@Quiver.Hom Ob (toCategory (@ofCategory.{u, v} Ob inst)).toQuiver X Y ≃ @Quiver.Hom Ob inst.toQuiver X Y)) := by sorry

end OMA.S_mo_420005
