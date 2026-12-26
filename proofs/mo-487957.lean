import OMAStatements.S_mo_487957
import Mathlib

namespace Aux487957
open OMA.S_mo_487957 CategoryTheory Bicategory
universe w v u v₁ u₁ v₂ u₂ v₃ u₃
variable {B : Type u₁} [Bicategory.{w, v₁} B] (F : B ⥤ᵖ Cat.{v, u}) (G₀ : B → Cat.{v, u}) (D : ∀ X, CategoryTheory.Equivalence (F.obj X) (G₀ X))

def idIso (X : B) : (transported F G₀ D).map (𝟙 X) ≅ 𝟙 (G₀ X) :=
  Cat.Hom.isoMk (NatIso.ofComponents (F := (D X).inverse ⋙ (F.map (𝟙 X)).toFunctor ⋙ (D X).functor) (G := 𝟭 (G₀ X))
    (fun y => (D X).functor.mapIso ((Cat.Hom.toNatIso (F.mapId X)).app ((D X).inverse.obj y)) ≪≫ (D X).counitIso.app y)
    (fun {y y'} f => by simp [← Functor.map_comp_assoc]))

def compIso {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (transported F G₀ D).map (f ≫ g) ≅ (transported F G₀ D).map f ≫ (transported F G₀ D).map g :=
  Cat.Hom.isoMk (NatIso.ofComponents (F := (D X).inverse ⋙ (F.map (f ≫ g)).toFunctor ⋙ (D Z).functor)
    (G := ((D X).inverse ⋙ (F.map f).toFunctor ⋙ (D Y).functor) ⋙ (D Y).inverse ⋙ (F.map g).toFunctor ⋙ (D Z).functor)
    (fun y => (D Z).functor.mapIso ((Cat.Hom.toNatIso (F.mapComp f g)).app ((D X).inverse.obj y) ≪≫
      (F.map g).toFunctor.mapIso ((D Y).unitIso.app ((F.map f).toFunctor.obj ((D X).inverse.obj y)))))
    (fun {y y'} f => by simp [← Functor.map_comp]))


section comps
variable {F}
lemma wl {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) (x : F.obj a) :
    (F.map₂ (f ◁ η)).toNatTrans.app x = (F.mapComp f g).hom.toNatTrans.app x ≫ (F.map₂ η).toNatTrans.app ((F.map f).toFunctor.obj x) ≫
      (F.mapComp f h).inv.toNatTrans.app x := by
  rw [F.map₂_whisker_left]; rfl
lemma wr {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) (x : F.obj a) :
    (F.map₂ (η ▷ h)).toNatTrans.app x = (F.mapComp f h).hom.toNatTrans.app x ≫ (F.map h).toFunctor.map ((F.map₂ η).toNatTrans.app x) ≫
      (F.mapComp g h).inv.toNatTrans.app x := by
  rw [F.map₂_whisker_right]; rfl
lemma as {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (x : F.obj a) :
    (F.map₂ (Bicategory.associator f g h).hom).toNatTrans.app x = (F.mapComp (f ≫ g) h).hom.toNatTrans.app x ≫ (F.map h).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app x) ≫
      (F.mapComp g h).inv.toNatTrans.app ((F.map f).toFunctor.obj x) ≫ (F.mapComp f (g ≫ h)).inv.toNatTrans.app x := by
  rw [F.map₂_associator]
  exact congrArg _ (congrArg _ (Category.id_comp _))
lemma lu {a b : B} (f : a ⟶ b) (x : F.obj a) :
    (F.map₂ (Bicategory.leftUnitor f).hom).toNatTrans.app x = (F.mapComp (𝟙 a) f).hom.toNatTrans.app x ≫ (F.map f).toFunctor.map ((F.mapId a).hom.toNatTrans.app x) := by
  rw [F.map₂_left_unitor]
  exact congrArg _ (Category.comp_id _)
lemma ru {a b : B} (f : a ⟶ b) (x : F.obj a) :
    (F.map₂ (Bicategory.rightUnitor f).hom).toNatTrans.app x = (F.mapComp f (𝟙 b)).hom.toNatTrans.app x ≫ (F.mapId b).hom.toNatTrans.app ((F.map f).toFunctor.obj x) := by
  rw [F.map₂_right_unitor]
  exact congrArg _ (Category.comp_id _)
lemma nat₂ {a b : B} {f g : a ⟶ b} (η : f ⟶ g) {x y : F.obj a} (k : x ⟶ y) :
    (F.map f).toFunctor.map k ≫ (F.map₂ η).toNatTrans.app y = (F.map₂ η).toNatTrans.app x ≫ (F.map g).toFunctor.map k :=
  (F.map₂ η).toNatTrans.naturality k
lemma natC {a b c : B} (f : a ⟶ b) (g : b ⟶ c) {x y : F.obj a} (k : x ⟶ y) :
    (F.map (f ≫ g)).toFunctor.map k ≫ (F.mapComp f g).hom.toNatTrans.app y =
      (F.mapComp f g).hom.toNatTrans.app x ≫ (F.map g).toFunctor.map ((F.map f).toFunctor.map k) :=
  (F.mapComp f g).hom.toNatTrans.naturality k
lemma natCi {a b c : B} (f : a ⟶ b) (g : b ⟶ c) {x y : F.obj a} (k : x ⟶ y) :
    (F.map g).toFunctor.map ((F.map f).toFunctor.map k) ≫ (F.mapComp f g).inv.toNatTrans.app y =
      (F.mapComp f g).inv.toNatTrans.app x ≫ (F.map (f ≫ g)).toFunctor.map k :=
  (F.mapComp f g).inv.toNatTrans.naturality k
lemma natI {a : B} {x y : F.obj a} (k : x ⟶ y) :
    (F.map (𝟙 a)).toFunctor.map k ≫ (F.mapId a).hom.toNatTrans.app y = (F.mapId a).hom.toNatTrans.app x ≫ k :=
  (F.mapId a).hom.toNatTrans.naturality k
lemma hi {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (x : F.obj a) :
    (F.mapComp f g).hom.toNatTrans.app x ≫ (F.mapComp f g).inv.toNatTrans.app x = 𝟙 _ :=
  congrArg (fun t => t.toNatTrans.app x) (F.mapComp f g).hom_inv_id
lemma ih {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (x : F.obj a) :
    (F.mapComp f g).inv.toNatTrans.app x ≫ (F.mapComp f g).hom.toNatTrans.app x = 𝟙 _ :=
  congrArg (fun t => t.toNatTrans.app x) (F.mapComp f g).inv_hom_id
end comps

lemma map_id_mid {C₁ : Type*} {C₂ : Type*} [Category* C₁] [Category* C₂] (H : C₁ ⥤ C₂) {x : C₂} {y : C₁} {z : C₂} (k : x ⟶ H.obj y) (m : H.obj y ⟶ z) :
    k ≫ H.map (𝟙 y) ≫ m = k ≫ m := by simp

section laws
variable {F G₀}
lemma L1 {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) (x : F.obj a) :
    (D c).functor.map ((F.map₂ (f ◁ η)).toNatTrans.app x) =
      (D c).functor.map ((F.mapComp f g).hom.toNatTrans.app x ≫ (F.map g).toFunctor.map ((D b).unitIso.hom.app ((F.map f).toFunctor.obj x))) ≫
      (D c).functor.map ((F.map₂ η).toNatTrans.app ((D b).inverse.obj ((D b).functor.obj ((F.map f).toFunctor.obj x)))) ≫
      (D c).functor.map ((F.map h).toFunctor.map ((D b).unitIso.inv.app ((F.map f).toFunctor.obj x)) ≫ (F.mapComp f h).inv.toNatTrans.app x) := by
  have h1 := nat₂ (F := F) η ((D b).unitIso.hom.app ((F.map f).toFunctor.obj x))
  simp only [Functor.id_obj, Functor.comp_obj] at h1
  rw [wl, ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  rw [Category.assoc, ← Category.assoc ((F.map g).toFunctor.map _), h1]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app]
  simp

lemma L2 {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) (x : F.obj a) :
    (D c).functor.map ((F.map₂ (η ▷ h)).toNatTrans.app x) =
      (D c).functor.map ((F.mapComp f h).hom.toNatTrans.app x ≫ (F.map h).toFunctor.map ((D b).unitIso.hom.app ((F.map f).toFunctor.obj x))) ≫
      (D c).functor.map ((F.map h).toFunctor.map ((D b).inverse.map ((D b).functor.map ((F.map₂ η).toNatTrans.app x)))) ≫
      (D c).functor.map ((F.map h).toFunctor.map ((D b).unitIso.inv.app ((F.map g).toFunctor.obj x)) ≫ (F.mapComp g h).inv.toNatTrans.app x) := by
  have h1 := (D b).unitIso.hom.naturality ((F.map₂ η).toNatTrans.app x)
  simp only [Functor.id_map, Functor.comp_map] at h1
  rw [wr, ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  simp only [Category.assoc, ← Functor.map_comp_assoc]
  rw [← reassoc_of% h1]
  simp

lemma L3 {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (x : F.obj a) :
    (D d).functor.map ((F.map₂ (Bicategory.associator f g h).hom).toNatTrans.app x) =
      (D d).functor.map ((F.mapComp (f ≫ g) h).hom.toNatTrans.app x ≫ (F.map h).toFunctor.map ((D c).unitIso.hom.app ((F.map (f ≫ g)).toFunctor.obj x))) ≫
      (D d).functor.map ((F.map h).toFunctor.map ((D c).inverse.map ((D c).functor.map
        ((F.mapComp f g).hom.toNatTrans.app x ≫ (F.map g).toFunctor.map ((D b).unitIso.hom.app ((F.map f).toFunctor.obj x)))))) ≫ 𝟙 _ ≫
      (D d).functor.map ((F.map h).toFunctor.map ((D c).unitIso.inv.app ((F.map g).toFunctor.obj ((D b).inverse.obj ((D b).functor.obj ((F.map f).toFunctor.obj x))))) ≫
        (F.mapComp g h).inv.toNatTrans.app ((D b).inverse.obj ((D b).functor.obj ((F.map f).toFunctor.obj x)))) ≫
      (D d).functor.map ((F.map (g ≫ h)).toFunctor.map ((D b).unitIso.inv.app ((F.map f).toFunctor.obj x)) ≫ (F.mapComp f (g ≫ h)).inv.toNatTrans.app x) := by
  have h1 := (D c).unitIso.hom.naturality ((F.mapComp f g).hom.toNatTrans.app x ≫ (F.map g).toFunctor.map ((D b).unitIso.hom.app ((F.map f).toFunctor.obj x)))
  simp only [Functor.id_map, Functor.comp_map] at h1
  have h2 := natCi (F := F) g h ((D b).unitIso.hom.app ((F.map f).toFunctor.obj x))
  simp only [Functor.id_obj, Functor.comp_obj] at h2
  rw [as, Category.id_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  simp only [Category.assoc, ← Functor.map_comp_assoc]
  rw [← reassoc_of% h1]
  simp only [Category.assoc, Iso.hom_inv_id_app, Functor.map_comp]
  congr 2
  refine Eq.trans ?_ (map_id_mid _ _ _).symm
  rw [reassoc_of% h2]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app]
  simp

lemma L4 {a b : B} (f : a ⟶ b) (y : G₀ a) :
    (D b).functor.map ((F.map₂ (Bicategory.leftUnitor f).hom).toNatTrans.app ((D a).inverse.obj y)) =
      (D b).functor.map ((F.mapComp (𝟙 a) f).hom.toNatTrans.app ((D a).inverse.obj y) ≫
        (F.map f).toFunctor.map ((D a).unitIso.hom.app ((F.map (𝟙 a)).toFunctor.obj ((D a).inverse.obj y)))) ≫
      (D b).functor.map ((F.map f).toFunctor.map ((D a).inverse.map ((D a).functor.map ((F.mapId a).hom.toNatTrans.app ((D a).inverse.obj y)) ≫
        (D a).counitIso.hom.app y))) ≫ 𝟙 _ := by
  have h1 := (D a).unitIso.hom.naturality ((F.mapId a).hom.toNatTrans.app ((D a).inverse.obj y))
  simp only [Functor.id_map, Functor.comp_map] at h1
  rw [lu, Category.comp_id, ← Functor.map_comp]
  congr 1
  rw [Category.assoc, ← Functor.map_comp, Functor.map_comp (D a).inverse, ← Category.assoc ((D a).unitIso.hom.app _), ← h1]
  simp

lemma L5 {a b : B} (f : a ⟶ b) (x : F.obj a) :
    (D b).functor.map ((F.map₂ (Bicategory.rightUnitor f).hom).toNatTrans.app x) =
      (D b).functor.map ((F.mapComp f (𝟙 b)).hom.toNatTrans.app x ≫ (F.map (𝟙 b)).toFunctor.map ((D b).unitIso.hom.app ((F.map f).toFunctor.obj x))) ≫
      ((D b).functor.map ((F.mapId b).hom.toNatTrans.app ((D b).inverse.obj ((D b).functor.obj ((F.map f).toFunctor.obj x)))) ≫
        (D b).counitIso.hom.app ((D b).functor.obj ((F.map f).toFunctor.obj x))) ≫ 𝟙 _ := by
  have h1 := natI (F := F) ((D b).unitIso.hom.app ((F.map f).toFunctor.obj x))
  simp only [Functor.id_obj, Functor.comp_obj] at h1
  rw [ru, Category.comp_id, ← Functor.map_comp_assoc, Category.assoc, h1]
  simp

lemma N1 {a b : B} {f g : a ⟶ b} (η : f ⟶ g) (x : F.obj a) :
    (D b).functor.map ((F.map₂ η).toNatTrans.app x) ≫ (D b).functor.map ((F.map g).toFunctor.map ((D a).unitIso.hom.app x)) =
      (D b).functor.map ((F.map f).toFunctor.map ((D a).unitIso.hom.app x)) ≫
        (D b).functor.map ((F.map₂ η).toNatTrans.app ((D a).inverse.obj ((D a).functor.obj x))) := by
  have h1 := nat₂ (F := F) η ((D a).unitIso.hom.app x)
  simp only [Functor.id_obj, Functor.comp_obj] at h1
  rw [← Functor.map_comp, ← Functor.map_comp, h1]

lemma N2 (a : B) (x : F.obj a) :
    (D a).functor.map ((F.map (𝟙 a)).toFunctor.map ((D a).unitIso.hom.app x)) ≫
      (D a).functor.map ((F.mapId a).hom.toNatTrans.app ((D a).inverse.obj ((D a).functor.obj x))) ≫ (D a).counitIso.hom.app ((D a).functor.obj x) =
    (D a).functor.map ((F.mapId a).hom.toNatTrans.app x) ≫ 𝟙 _ ≫ 𝟙 _ := by
  have h1 := natI (F := F) ((D a).unitIso.hom.app x)
  simp only [Functor.id_obj, Functor.comp_obj] at h1
  rw [← Functor.map_comp_assoc, h1]
  simp

lemma N3 {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (x : F.obj a) :
    (D c).functor.map ((F.map (f ≫ g)).toFunctor.map ((D a).unitIso.hom.app x)) ≫
      (D c).functor.map ((F.mapComp f g).hom.toNatTrans.app ((D a).inverse.obj ((D a).functor.obj x)) ≫
        (F.map g).toFunctor.map ((D b).unitIso.hom.app ((F.map f).toFunctor.obj ((D a).inverse.obj ((D a).functor.obj x))))) =
    (D c).functor.map ((F.mapComp f g).hom.toNatTrans.app x) ≫ 𝟙 _ ≫
      (D c).functor.map ((F.map g).toFunctor.map ((D b).unitIso.hom.app ((F.map f).toFunctor.obj x))) ≫ 𝟙 _ ≫
      (D c).functor.map ((F.map g).toFunctor.map ((D b).inverse.map ((D b).functor.map ((F.map f).toFunctor.map ((D a).unitIso.hom.app x))))) ≫ 𝟙 _ := by
  have h1 := natC (F := F) f g ((D a).unitIso.hom.app x)
  simp only [Functor.id_obj, Functor.comp_obj] at h1
  have h2 := (D b).unitIso.hom.naturality ((F.map f).toFunctor.map ((D a).unitIso.hom.app x))
  simp only [Functor.id_map, Functor.comp_map, Functor.id_obj, Functor.comp_obj] at h2
  rw [Category.id_comp, Category.id_comp, Category.comp_id, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  rw [← Functor.map_comp, ← h2, Functor.map_comp, reassoc_of% h1]
end laws

def G : B ⥤ᵖ Cat.{v, u} where
  toPrelaxFunctor := transported F G₀ D
  mapId := idIso F G₀ D
  mapComp := compIso F G₀ D
  map₂_whisker_left {a b c} f g h η := by
    ext y; exact L1 D f η ((D a).inverse.obj y)
  map₂_whisker_right {a b c f g} η h := by
    ext y; exact L2 D η h ((D a).inverse.obj y)
  map₂_associator {a b c d} f g h := by
    ext y; exact L3 D f g h ((D a).inverse.obj y)
  map₂_left_unitor {a b} f := by
    ext y; exact L4 D f y
  map₂_right_unitor {a b} f := by
    ext y; exact L5 D f ((D a).inverse.obj y)

def eta : F.StrongTrans (G F G₀ D) where
  app X := (D X).functor.toCatHom
  naturality {X Y} f := Cat.Hom.isoMk (NatIso.ofComponents (F := (F.map f).toFunctor ⋙ (D Y).functor)
    (G := (D X).functor ⋙ (D X).inverse ⋙ (F.map f).toFunctor ⋙ (D Y).functor)
    (fun x => (D Y).functor.mapIso ((F.map f).toFunctor.mapIso ((D X).unitIso.app x)))
    (fun {x y} k => by
      have h := (D X).unitIso.hom.naturality k
      simp only [Functor.id_map, Functor.comp_map] at h
      change (D Y).functor.map ((F.map f).toFunctor.map k) ≫ (D Y).functor.map ((F.map f).toFunctor.map ((D X).unitIso.hom.app y)) =
        (D Y).functor.map ((F.map f).toFunctor.map ((D X).unitIso.hom.app x)) ≫ (D Y).functor.map ((F.map f).toFunctor.map ((D X).inverse.map ((D X).functor.map k)))
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, h]))
  naturality_naturality {a b f g} η := by
    ext x; exact N1 D η x
  naturality_id a := by
    ext x; exact N2 D a x
  naturality_comp {a b c} f g := by
    ext x; exact N3 D f g x

lemma partG : ∃ G : B ⥤ᵖ Cat.{v, u}, G.toPrelaxFunctor = transported F G₀ D ∧
        ∃ η : F.StrongTrans G, ∀ X, η.app X ≍ (D X).functor.toCatHom :=
  ⟨G F G₀ D, rfl, eta F G₀ D, fun _ => HEq.rfl⟩
end Aux487957

namespace Aux487957
open OMA.S_mo_487957 CategoryTheory MonoidalCategory
universe v₂ u₂ v₃ u₃
variable {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] [SymmetricCategory C]
      {A : Type u₃} [Category.{v₃} A] [MonoidalCategory A] [SymmetricCategory A]
      (F : C ⥤ A) [F.LaxBraided] (G₀ : C → A) (e : ∀ X, F.obj X ≅ G₀ X)
open Functor.LaxMonoidal

lemma cm {X Y : C} (f : X ⟶ Y) : (F.copyObj G₀ e).map f = (e X).inv ≫ F.map f ≫ (e Y).hom := rfl

/-- the transported tensorator -/
def mu (X Y : C) : G₀ X ⊗ G₀ Y ⟶ G₀ (X ⊗ Y) := ((e X).inv ⊗ₘ (e Y).inv) ≫ μ F X Y ≫ (e _).hom

lemma e_mu (X Y : C) : ((e X).hom ⊗ₘ (e Y).hom) ≫ ((e X).inv ⊗ₘ (e Y).inv) ≫ μ F X Y ≫ (e _).hom = μ F X Y ≫ (e _).hom := by
  rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
  simp

lemma e_mu' (X Y : C) : ((e X).hom ⊗ₘ (e Y).hom) ≫ mu F G₀ e X Y = μ F X Y ≫ (e _).hom := e_mu F G₀ e X Y

/-- the transported action on arrows -/
def mm {X Y : C} (f : X ⟶ Y) : G₀ X ⟶ G₀ Y := (e X).inv ≫ F.map f ≫ (e Y).hom

omit [MonoidalCategory C] [SymmetricCategory C] [MonoidalCategory A] [SymmetricCategory A] [F.LaxBraided] in
lemma e_map {X Y : C} (f : X ⟶ Y) : (e X).hom ≫ mm F G₀ e f = F.map f ≫ (e Y).hom := by simp [mm]

lemma nl {X Y : C} (f : X ⟶ Y) (X' : C) : mm F G₀ e f ▷ G₀ X' ≫ mu F G₀ e Y X' = mu F G₀ e X X' ≫ mm F G₀ e (f ▷ X') := by
  rw [← cancel_epi ((e X).hom ⊗ₘ (e X').hom), ← Category.assoc, ← Category.assoc, e_mu', ← tensorHom_id, tensorHom_comp_tensorHom, e_map,
    Category.assoc, e_map, Category.comp_id, ← μ_natural_left_assoc, ← e_mu', ← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]

lemma nr {X Y : C} (X' : C) (f : X ⟶ Y) : G₀ X' ◁ mm F G₀ e f ≫ mu F G₀ e X' Y = mu F G₀ e X' X ≫ mm F G₀ e (X' ◁ f) := by
  rw [← cancel_epi ((e X').hom ⊗ₘ (e X).hom), ← Category.assoc, ← Category.assoc, e_mu', ← id_tensorHom, tensorHom_comp_tensorHom, e_map,
    Category.assoc, e_map, Category.comp_id, ← μ_natural_right_assoc, ← e_mu', ← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]

lemma asso (X Y Z : C) : mu F G₀ e X Y ▷ G₀ Z ≫ mu F G₀ e (X ⊗ Y) Z ≫ mm F G₀ e (MonoidalCategory.associator X Y Z).hom =
      (MonoidalCategory.associator (G₀ X) (G₀ Y) (G₀ Z)).hom ≫ G₀ X ◁ mu F G₀ e Y Z ≫ mu F G₀ e X (Y ⊗ Z) := by
  rw [← cancel_epi (((e X).hom ⊗ₘ (e Y).hom) ⊗ₘ (e Z).hom)]
  have l : (((e X).hom ⊗ₘ (e Y).hom) ⊗ₘ (e Z).hom) ≫ mu F G₀ e X Y ▷ G₀ Z = μ F X Y ▷ F.obj Z ≫ ((e _).hom ⊗ₘ (e Z).hom) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, e_mu', Category.comp_id, Category.id_comp]
  have r : ((e X).hom ⊗ₘ ((e Y).hom ⊗ₘ (e Z).hom)) ≫ G₀ X ◁ mu F G₀ e Y Z = F.obj X ◁ μ F Y Z ≫ ((e X).hom ⊗ₘ (e _).hom) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, e_mu', Category.comp_id, Category.id_comp]
  rw [← Category.assoc, l, Category.assoc, ← Category.assoc (_ ⊗ₘ _) (mu F G₀ e _ _), e_mu', Category.assoc, e_map, associator_naturality_assoc,
    ← Category.assoc (_ ⊗ₘ (_ ⊗ₘ _)), r, Category.assoc, e_mu', ← Category.assoc, ← Category.assoc, Category.assoc (μ F X Y ▷ _), associativity]
  simp only [Category.assoc]

lemma lun (X : C) : (MonoidalCategory.leftUnitor (G₀ X)).hom = (Functor.LaxMonoidal.ε F ≫ (e _).hom) ▷ G₀ X ≫ mu F G₀ e _ X ≫ mm F G₀ e (MonoidalCategory.leftUnitor X).hom := by
  rw [← cancel_epi (𝟙_ A ◁ (e X).hom), MonoidalCategory.leftUnitor_naturality]
  have l : 𝟙_ A ◁ (e X).hom ≫ (Functor.LaxMonoidal.ε F ≫ (e _).hom) ▷ G₀ X = Functor.LaxMonoidal.ε F ▷ F.obj X ≫ ((e _).hom ⊗ₘ (e X).hom) := by
    rw [← id_tensorHom, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, Category.id_comp]
  rw [← Category.assoc, l, Category.assoc, ← Category.assoc (_ ⊗ₘ _), e_mu', Category.assoc, e_map, left_unitality F X]
  simp only [Category.assoc]

lemma run (X : C) : (MonoidalCategory.rightUnitor (G₀ X)).hom = G₀ X ◁ (Functor.LaxMonoidal.ε F ≫ (e _).hom) ≫ mu F G₀ e X _ ≫ mm F G₀ e (MonoidalCategory.rightUnitor X).hom := by
  rw [← cancel_epi ((e X).hom ▷ 𝟙_ A), MonoidalCategory.rightUnitor_naturality]
  have l : (e X).hom ▷ 𝟙_ A ≫ G₀ X ◁ (Functor.LaxMonoidal.ε F ≫ (e _).hom) = F.obj X ◁ Functor.LaxMonoidal.ε F ≫ ((e X).hom ⊗ₘ (e _).hom) := by
    rw [← tensorHom_id, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, Category.id_comp]
  rw [← Category.assoc, l, Category.assoc, ← Category.assoc (_ ⊗ₘ _), e_mu', Category.assoc, e_map, right_unitality F X]
  simp only [Category.assoc]

def lax : (F.copyObj G₀ e).LaxMonoidal where
  «ε» := Functor.LaxMonoidal.ε F ≫ (e _).hom
  «μ» X Y := mu F G₀ e X Y
  μ_natural_left {X Y} f X' := nl F G₀ e f X'
  μ_natural_right {X Y} X' f := nr F G₀ e X' f
  associativity X Y Z := asso F G₀ e X Y Z
  left_unitality X := lun F G₀ e X
  right_unitality X := run F G₀ e X

lemma laxMon : letI := lax F G₀ e; NatTrans.IsMonoidal (F.isoCopyObj G₀ e).hom := by
  letI := lax F G₀ e
  exact { unit := rfl, tensor := fun X Y => (e_mu' F G₀ e X Y).symm }

lemma partM : ∃! l : (F.copyObj G₀ e).LaxBraided, letI := l; NatTrans.IsMonoidal (F.isoCopyObj G₀ e).hom := by
  letI l₀ := lax F G₀ e
  haveI := laxMon F G₀ e
  let l : (F.copyObj G₀ e).LaxBraided := Functor.LaxBraided.ofNatIso (F.isoCopyObj G₀ e)
  refine ⟨l, laxMon F G₀ e, ?_⟩
  intro l' hl'
  have h1 : l'.toLaxMonoidal = l₀ := by
    have hε : l'.toLaxMonoidal.ε = l₀.ε := hl'.unit.symm.trans rfl
    have hμ : l'.toLaxMonoidal.μ = l₀.μ := by
      funext X Y
      have a1 := hl'.tensor X Y
      have a2 := (laxMon F G₀ e).tensor X Y
      exact (cancel_epi ((e X).hom ⊗ₘ (e Y).hom)).1 (a1.symm.trans a2)
    generalize l'.toLaxMonoidal = m at hε hμ
    cases m
    cases hε
    cases hμ
    rfl
  have h2 : ∀ (m₁ m₂ : (F.copyObj G₀ e).LaxBraided), m₁.toLaxMonoidal = m₂.toLaxMonoidal → m₁ = m₂ := by
    rintro ⟨⟩ ⟨⟩ h
    cases h
    rfl
  exact h2 _ _ h1
end Aux487957

open OMA.S_mo_487957 Aux487957 in
theorem OMA.solution : type_of% @OMA.S_mo_487957.main :=
  ⟨fun F G₀ D => partG F G₀ D, fun F _ G₀ e => partM F G₀ e⟩
