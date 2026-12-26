import OMAStatements.S_mo_339537
import Mathlib

namespace Aux339537
open OMA.S_mo_339537 CategoryTheory Functor Opposite IsHomLift
universe v u v₁ u₁ v₂ u₂

section pull
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (p : D ⥤ C)

/-- The underlying object of an object of a fibre. -/
def ob {S : C} (a : Fiber p S) : D := a.1
/-- The underlying morphism of a morphism of a fibre. -/
def mo {S : C} {a b : Fiber p S} (φ : a ⟶ b) : ob p a ⟶ ob p b := φ.1
/-- Build a morphism of a fibre. -/
def mk {S : C} {a b : Fiber p S} (m : ob p a ⟶ ob p b) (h : p.IsHomLift (𝟙 S) m) : a ⟶ b := ⟨m, h⟩

lemma mo_ext {S : C} {a b : Fiber p S} {φ ψ : a ⟶ b} (h : mo p φ = mo p ψ) : φ = ψ := Subtype.ext h
lemma mo_mk {S : C} {a b : Fiber p S} (m : ob p a ⟶ ob p b) (h : p.IsHomLift (𝟙 S) m) : mo p (mk p m h) = m := rfl
lemma mo_id {S : C} (a : Fiber p S) : mo p (𝟙 a) = 𝟙 _ := rfl
lemma mo_comp {S : C} {a b c : Fiber p S} (φ : a ⟶ b) (ψ : b ⟶ c) : mo p (φ ≫ ψ) = mo p φ ≫ mo p ψ := rfl
instance mo_lift {S : C} {a b : Fiber p S} (φ : a ⟶ b) : p.IsHomLift (𝟙 S) (mo p φ) := φ.2

variable [p.IsFibered]

noncomputable def po {R S : C} (f : R ⟶ S) (a : Fiber p S) : Fiber p R :=
  ⟨IsPreFibered.pullbackObj a.2 f, IsPreFibered.pullbackObj_proj a.2 f⟩

noncomputable def l0 {R S : C} (f : R ⟶ S) (a : Fiber p S) : ob p (po p f a) ⟶ ob p a := IsPreFibered.pullbackMap a.2 f

instance l0_cart {R S : C} (f : R ⟶ S) (a : Fiber p S) : p.IsCartesian f (l0 p f a) := IsPreFibered.pullbackMap.IsCartesian a.2 f

noncomputable def lft0 {R S : C} (f : R ⟶ S) (a : Fiber p S) (x : Fiber p R) (ψ : ob p x ⟶ ob p a) [p.IsHomLift f ψ] : x ⟶ po p f a :=
  mk p (IsStronglyCartesian.map p f (l0 p f a) (Category.id_comp f).symm ψ) inferInstance

lemma lft0_l {R S : C} (f : R ⟶ S) (a : Fiber p S) (x : Fiber p R) (ψ : ob p x ⟶ ob p a) [p.IsHomLift f ψ] :
    mo p (lft0 p f a x ψ) ≫ l0 p f a = ψ :=
  IsStronglyCartesian.fac p f (l0 p f a) (Category.id_comp f).symm ψ

lemma pext0 {R S : C} (f : R ⟶ S) (a : Fiber p S) {x : Fiber p R} (χ χ' : x ⟶ po p f a) (h : mo p χ ≫ l0 p f a = mo p χ' ≫ l0 p f a) : χ = χ' :=
  mo_ext p (IsStronglyCartesian.ext p f (l0 p f a) (𝟙 R) h)

lemma l0_lift {R S : C} (f : R ⟶ S) (a : Fiber p S) : p.IsHomLift f (l0 p f a) := (l0_cart p f a).toIsHomLift

instance vert_lift {R S : C} (f : R ⟶ S) {a b : Fiber p S} (φ : a ⟶ b) : p.IsHomLift f (l0 p f a ≫ mo p φ) :=
  haveI h1 := l0_lift p f a
  haveI h2 := mo_lift p φ
  IsHomLift.comp_lift_id_right p f (l0 p f a) (mo p φ)

noncomputable def pb {R S : C} (f : R ⟶ S) : Fiber p S ⥤ Fiber p R where
  obj a := po p f a
  map {a b} φ := lft0 p f b (po p f a) (l0 p f a ≫ mo p φ)
  map_id a := pext0 p f a _ _ (by rw [lft0_l, mo_id, mo_id, Category.comp_id, Category.id_comp])
  map_comp {a b c} φ ψ := pext0 p f c _ _ (by
    rw [lft0_l, mo_comp, mo_comp, Category.assoc, lft0_l, ← Category.assoc, ← Category.assoc, lft0_l])

noncomputable def l {R S : C} (f : R ⟶ S) (a : Fiber p S) : ob p ((pb p f).obj a) ⟶ ob p a := l0 p f a

instance l_cart {R S : C} (f : R ⟶ S) (a : Fiber p S) : p.IsCartesian f (l p f a) := l0_cart p f a

lemma l_lift {R S : C} (f : R ⟶ S) (a : Fiber p S) : p.IsHomLift f (l p f a) := (l_cart p f a).toIsHomLift

noncomputable def lft {R S : C} (f : R ⟶ S) (a : Fiber p S) (x : Fiber p R) (ψ : ob p x ⟶ ob p a) [p.IsHomLift f ψ] : x ⟶ (pb p f).obj a :=
  lft0 p f a x ψ

lemma lft_l {R S : C} (f : R ⟶ S) (a : Fiber p S) (x : Fiber p R) (ψ : ob p x ⟶ ob p a) [p.IsHomLift f ψ] :
    mo p (lft p f a x ψ) ≫ l p f a = ψ := lft0_l p f a x ψ

noncomputable def lftE {R S : C} (f : R ⟶ S) (a : Fiber p S) (x : Fiber p R) (ψ : ob p x ⟶ ob p a) (h : p.IsHomLift f ψ) : x ⟶ (pb p f).obj a :=
  lft p f a x ψ

lemma lftE_l {R S : C} (f : R ⟶ S) (a : Fiber p S) (x : Fiber p R) (ψ : ob p x ⟶ ob p a) (h : p.IsHomLift f ψ) :
    mo p (lftE p f a x ψ h) ≫ l p f a = ψ := lft_l p f a x ψ

lemma pext {R S : C} (f : R ⟶ S) (a : Fiber p S) {x : Fiber p R} (χ χ' : x ⟶ (pb p f).obj a) (h : mo p χ ≫ l p f a = mo p χ' ≫ l p f a) : χ = χ' :=
  pext0 p f a χ χ' h

lemma map_l {R S : C} (f : R ⟶ S) {a b : Fiber p S} (φ : a ⟶ b) : mo p ((pb p f).map φ) ≫ l p f b = l p f a ≫ mo p φ :=
  lft0_l p f b (po p f a) (l0 p f a ≫ mo p φ)

lemma map_l_assoc {R S : C} (f : R ⟶ S) {a b : Fiber p S} (φ : a ⟶ b) {Z : D} (k : ob p b ⟶ Z) :
    mo p ((pb p f).map φ) ≫ l p f b ≫ k = l p f a ≫ mo p φ ≫ k := by rw [← Category.assoc, map_l, Category.assoc]

lemma eq_l {R S : C} {f f' : R ⟶ S} (h : f = f') (a : Fiber p S) (h' : (pb p f).obj a = (pb p f').obj a) :
    mo p (eqToHom h') ≫ l p f' a = l p f a := by
  subst h
  exact Category.id_comp _

noncomputable def idHom (S : C) (a : Fiber p S) : (pb p (𝟙 S)).obj a ⟶ a := mk p (l p (𝟙 S) a) inferInstance

lemma idHom_l (S : C) (a : Fiber p S) : mo p (idHom p S a) = l p (𝟙 S) a := rfl

noncomputable def idInv (S : C) (a : Fiber p S) : a ⟶ (pb p (𝟙 S)).obj a :=
  haveI : p.IsHomLift (𝟙 S) (𝟙 (ob p a)) := mo_lift p (𝟙 a)
  lft p (𝟙 S) a a (𝟙 (ob p a))

lemma idInv_l (S : C) (a : Fiber p S) : mo p (idInv p S a) ≫ l p (𝟙 S) a = 𝟙 _ :=
  haveI : p.IsHomLift (𝟙 S) (𝟙 (ob p a)) := mo_lift p (𝟙 a)
  lft_l p (𝟙 S) a a (𝟙 (ob p a))

lemma id1 (S : C) (a : Fiber p S) : idHom p S a ≫ idInv p S a = 𝟙 _ :=
  pext p _ _ _ _ (by rw [mo_comp, Category.assoc, idInv_l, idHom_l, Category.comp_id, mo_id, Category.id_comp])

lemma id2 (S : C) (a : Fiber p S) : idInv p S a ≫ idHom p S a = 𝟙 _ :=
  mo_ext p (by rw [mo_comp, idHom_l, idInv_l, mo_id])

lemma id3 (S : C) {a b : Fiber p S} (φ : a ⟶ b) : (pb p (𝟙 S)).map φ ≫ idHom p S b = idHom p S a ≫ φ :=
  mo_ext p (by rw [mo_comp, mo_comp, idHom_l, map_l, idHom_l])

noncomputable def idIso (S : C) : pb p (𝟙 S) ≅ 𝟭 (Fiber p S) :=
  NatIso.ofComponents (fun a =>
    { hom := idHom p S a
      inv := idInv p S a
      hom_inv_id := id1 p S a
      inv_hom_id := id2 p S a })
    (fun {a b} φ => id3 p S φ)

instance lls {R S T : C} (g : R ⟶ S) (f : S ⟶ T) (a : Fiber p T) : p.IsStronglyCartesian (g ≫ f) (l p g ((pb p f).obj a) ≫ l p f a) :=
  inferInstance

noncomputable def cHom {R S T : C} (g : R ⟶ S) (f : S ⟶ T) (a : Fiber p T) : (pb p (g ≫ f)).obj a ⟶ (pb p g).obj ((pb p f).obj a) :=
  mk p (IsStronglyCartesian.map p (g ≫ f) (l p g ((pb p f).obj a) ≫ l p f a) (Category.id_comp (g ≫ f)).symm (l p (g ≫ f) a)) inferInstance

lemma cHom_l {R S T : C} (g : R ⟶ S) (f : S ⟶ T) (a : Fiber p T) :
    mo p (cHom p g f a) ≫ l p g ((pb p f).obj a) ≫ l p f a = l p (g ≫ f) a :=
  IsStronglyCartesian.fac p (g ≫ f) (l p g ((pb p f).obj a) ≫ l p f a) (Category.id_comp (g ≫ f)).symm (l p (g ≫ f) a)

lemma cHom_l_assoc {R S T : C} (g : R ⟶ S) (f : S ⟶ T) (a : Fiber p T) {Z : D} (k : ob p a ⟶ Z) :
    mo p (cHom p g f a) ≫ l p g ((pb p f).obj a) ≫ l p f a ≫ k = l p (g ≫ f) a ≫ k := by rw [← cHom_l]; simp only [Category.assoc]

noncomputable def cInv {R S T : C} (g : R ⟶ S) (f : S ⟶ T) (a : Fiber p T) : (pb p g).obj ((pb p f).obj a) ⟶ (pb p (g ≫ f)).obj a :=
  lft p (g ≫ f) a _ (l p g ((pb p f).obj a) ≫ l p f a)

lemma cInv_l {R S T : C} (g : R ⟶ S) (f : S ⟶ T) (a : Fiber p T) :
    mo p (cInv p g f a) ≫ l p (g ≫ f) a = l p g ((pb p f).obj a) ≫ l p f a := lft_l _ _ _ _ _

lemma cInv_l_assoc {R S T : C} (g : R ⟶ S) (f : S ⟶ T) (a : Fiber p T) {Z : D} (k : ob p a ⟶ Z) :
    mo p (cInv p g f a) ≫ l p (g ≫ f) a ≫ k = l p g ((pb p f).obj a) ≫ l p f a ≫ k := by
  rw [← Category.assoc, cInv_l, Category.assoc]

lemma pext2 {R S T : C} (g : R ⟶ S) (f : S ⟶ T) (a : Fiber p T) {x : Fiber p R} (χ χ' : x ⟶ (pb p g).obj ((pb p f).obj a))
    (h : mo p χ ≫ l p g ((pb p f).obj a) ≫ l p f a = mo p χ' ≫ l p g ((pb p f).obj a) ≫ l p f a) : χ = χ' :=
  mo_ext p (IsStronglyCartesian.ext p (g ≫ f) (l p g ((pb p f).obj a) ≫ l p f a) (𝟙 R) h)

lemma c1 {R S T : C} (g : R ⟶ S) (f : S ⟶ T) (a : Fiber p T) : cHom p g f a ≫ cInv p g f a = 𝟙 _ :=
  pext p _ _ _ _ (by rw [mo_comp, Category.assoc, cInv_l, cHom_l, mo_id, Category.id_comp])

lemma c2 {R S T : C} (g : R ⟶ S) (f : S ⟶ T) (a : Fiber p T) : cInv p g f a ≫ cHom p g f a = 𝟙 _ :=
  pext2 p _ _ _ _ _ (by rw [mo_comp, Category.assoc, cHom_l, cInv_l, mo_id, Category.id_comp])

lemma c3 {R S T : C} (g : R ⟶ S) (f : S ⟶ T) {a b : Fiber p T} (φ : a ⟶ b) :
    (pb p (g ≫ f)).map φ ≫ cHom p g f b = cHom p g f a ≫ (pb p g).map ((pb p f).map φ) :=
  pext2 p _ _ _ _ _ (by
    rw [mo_comp, Category.assoc, cHom_l, map_l, mo_comp, Category.assoc, map_l_assoc, map_l, cHom_l_assoc])

noncomputable def cIso {R S T : C} (g : R ⟶ S) (f : S ⟶ T) : pb p (g ≫ f) ≅ pb p f ⋙ pb p g :=
  NatIso.ofComponents (fun a =>
    { hom := cHom p g f a
      inv := cInv p g f a
      hom_inv_id := c1 p g f a
      inv_hom_id := c2 p g f a })
    (fun {a b} φ => c3 p g f φ)
end pull
end Aux339537

namespace Aux339537
open OMA.S_mo_339537 CategoryTheory Functor Opposite IsHomLift Bicategory
universe v u

section ps
variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D] (p : D ⥤ C) [p.IsFibered]

lemma cat_ext {X Y : Cat.{v, u}} {F G : X ⟶ Y} (α β : F ⟶ G) (h : ∀ x, α.toNatTrans.app x = β.toNatTrans.app x) : α = β :=
  Cat.Hom₂.ext (NatTrans.ext (funext h))

lemma assoc_aux {R S T U : C} (h : R ⟶ S) (g : S ⟶ T) (f : T ⟶ U) (a : Fiber p U)
    (e : (pb p (h ≫ g ≫ f)).obj a = (pb p ((h ≫ g) ≫ f)).obj a) :
    cHom p h (g ≫ f) a ≫ (pb p h).map (cHom p g f a) ≫ 𝟙 _ ≫ cInv p h g ((pb p f).obj a) ≫ cInv p (h ≫ g) f a = eqToHom e := by
  apply pext
  rw [eq_l p (Category.assoc h g f).symm, Category.id_comp]
  simp only [mo_comp, Category.assoc]
  rw [cInv_l, cInv_l_assoc, map_l_assoc, cHom_l, cHom_l]

lemma unit_aux1 {R S : C} (f : R ⟶ S) (a : Fiber p S) (e : (pb p (f ≫ 𝟙 S)).obj a = (pb p f).obj a) :
    cHom p f (𝟙 S) a ≫ (pb p f).map (idHom p S a) ≫ 𝟙 _ = eqToHom e := by
  apply pext
  refine Eq.trans ?_ (eq_l p (Category.comp_id f) a e).symm
  rw [Category.comp_id ((pb p f).map _), mo_comp, Category.assoc, map_l, idHom_l, cHom_l]

lemma unit_aux2 {R S : C} (f : R ⟶ S) (a : Fiber p S) (e : (pb p (𝟙 R ≫ f)).obj a = (pb p f).obj a) :
    cHom p (𝟙 R) f a ≫ idHom p R ((pb p f).obj a) ≫ 𝟙 _ = eqToHom e := by
  apply pext
  refine Eq.trans ?_ (eq_l p (Category.id_comp f) a e).symm
  rw [Category.comp_id, mo_comp, Category.assoc, idHom_l, cHom_l]

lemma ee3 {a b c : C} (h : a = b) (h' : b = c) (h'' : c = a) : 𝟙 a = eqToHom h ≫ eqToHom h' ≫ eqToHom h'' := by simp

lemma ee {a b : C} (h : a = b) (h' : b = a) : eqToHom h ≫ eqToHom h' = 𝟙 a := by simp

/-- The pseudofunctor of fibres. -/
noncomputable def ps : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, u} :=
  LocallyDiscrete.mkPseudofunctor (fun S => Cat.of (Fiber p S.unop)) (fun f => (pb p f.unop).toCatHom)
    (fun S => Cat.Hom.isoMk (idIso p S.unop)) (fun f g => Cat.Hom.isoMk (cIso p g.unop f.unop))
    (fun f g h => cat_ext _ _ fun a => by
      rw [Cat.eqToHom_app]
      exact assoc_aux p h.unop g.unop f.unop a _)
    (fun f => cat_ext _ _ fun a => by
      rw [Cat.eqToHom_app]
      exact unit_aux1 p f.unop a _)
    (fun f => cat_ext _ _ fun a => by
      rw [Cat.eqToHom_app]
      exact unit_aux2 p f.unop a _)

open Pseudofunctor CoGrothendieck

lemma eq_l' {X Y : (ps p).CoGrothendieck} {f f' : X.base ⟶ Y.base} (h : f = f')
    (e : ((ps p).map f.op.toLoc).toFunctor.obj Y.fiber = ((ps p).map f'.op.toLoc).toFunctor.obj Y.fiber) :
    mo p (S := X.base) (a := (pb p f).obj Y.fiber) (b := (pb p f').obj Y.fiber) (eqToHom e) ≫ l p f' Y.fiber = l p f Y.fiber :=
  eq_l p h Y.fiber e

/-- The value on morphisms of the functor from the Grothendieck construction. -/
noncomputable def Em {X Y : (ps p).CoGrothendieck} (f : X ⟶ Y) : ob p (S := X.base) X.fiber ⟶ ob p (S := Y.base) Y.fiber :=
  mo p (S := X.base) (a := X.fiber) (b := (pb p f.base).obj Y.fiber) f.fiber ≫ l p f.base Y.fiber

lemma comp_l {R S : C} (f : R ⟶ S) (a : Fiber p S) (x : Fiber p R) (φ : x ⟶ (pb p f).obj a) : p.IsHomLift f (mo p φ ≫ l p f a) :=
  haveI := l_lift p f a
  haveI := mo_lift p φ
  inferInstance

lemma Em_lift {X Y : (ps p).CoGrothendieck} (f : X ⟶ Y) : p.IsHomLift f.base (Em p f) :=
  comp_l p f.base Y.fiber X.fiber f.fiber

lemma ext_aux {R S : C} {f f' : R ⟶ S} (h : f = f') (a : Fiber p S) (x : Fiber p R) (φ : x ⟶ (pb p f).obj a) (φ' : x ⟶ (pb p f').obj a)
    (e : (pb p f').obj a = (pb p f).obj a) (h' : mo p φ ≫ l p f a = mo p φ' ≫ l p f' a) : φ = φ' ≫ eqToHom e := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  exact pext p f a _ _ h'

lemma Em_ext {X Y : (ps p).CoGrothendieck} (f g : X ⟶ Y) (h : f.base = g.base) (h' : Em p f = Em p g) : f = g := by
  exact CoGrothendieck.Hom.ext f g h (ext_aux p h Y.fiber X.fiber f.fiber g.fiber _ h')

lemma comp_aux {R S T : C} (f : R ⟶ S) (g : S ⟶ T) (z : Fiber p T) (x : Fiber p R) (y : Fiber p S) (φ : x ⟶ (pb p f).obj y) (ψ : y ⟶ (pb p g).obj z) :
    mo p (φ ≫ (pb p f).map ψ ≫ cInv p f g z) ≫ l p (f ≫ g) z = (mo p φ ≫ l p f y) ≫ mo p ψ ≫ l p g z := by
  simp only [mo_comp, Category.assoc]
  rw [cInv_l, map_l_assoc]

/-- The functor from the Grothendieck construction of the pseudofunctor of fibres to D. -/
noncomputable def E : (ps p).CoGrothendieck ⥤ D where
  obj X := ob p (S := X.base) X.fiber
  map f := Em p f
  map_id X := idInv_l p X.base X.fiber
  map_comp {X Y Z} f g := comp_aux p f.base g.base Z.fiber X.fiber Y.fiber f.fiber g.fiber



/-- The object of the Grothendieck construction attached to an object of D. -/
def Go (a : D) : (ps p).CoGrothendieck := ⟨p.obj a, (⟨a, rfl⟩ : Fiber p (p.obj a))⟩

/-- An object of D as an object of its fibre. -/
def fo (a : D) : Fiber p (p.obj a) := ⟨a, rfl⟩

def fm {a b : D} (φ : a ⟶ b) : ob p (fo p a) ⟶ ob p (fo p b) := φ

instance fm_lift {a b : D} (φ : a ⟶ b) : p.IsHomLift (p.map φ) (fm p φ) := IsHomLift.map φ

noncomputable def Gm {a b : D} (φ : a ⟶ b) : Go p a ⟶ Go p b := ⟨p.map φ, lft p (p.map φ) (fo p b) (fo p a) (fm p φ)⟩

lemma E_Gm {a b : D} (φ : a ⟶ b) : Em p (Gm p φ) = φ := lft_l p (p.map φ) (fo p b) (fo p a) (fm p φ)

noncomputable def G : D ⥤ (ps p).CoGrothendieck where
  obj a := Go p a
  map φ := Gm p φ
  map_id a := Em_ext p _ _ (p.map_id a) ((E_Gm p (𝟙 a)).trans ((E p).map_id (Go p a)).symm)
  map_comp {a b c} φ ψ := Em_ext p _ _ (p.map_comp φ ψ) ((E_Gm p (φ ≫ ψ)).trans (by
    refine Eq.trans ?_ ((E p).map_comp (Gm p φ) (Gm p ψ)).symm
    exact congrArg₂ (fun x y => x ≫ y) (E_Gm p φ).symm (E_Gm p ψ).symm))

lemma Ew (X : (ps p).CoGrothendieck) : p.obj (ob p (S := X.base) X.fiber) = X.base := (show Fiber p X.base from X.fiber).2

/-- The functor E as a functor over C. -/
noncomputable def Eb : BasedCategory.ofFunctor (forget (ps p)) ⟶ BasedCategory.ofFunctor p :=
  { toFunctor := E p
    w := CategoryTheory.Functor.ext (Ew p) (fun X Y f => by
      haveI := Em_lift p f
      exact IsHomLift.fac' p f.base (Em p f)) }

/-- The functor G as a functor over C. -/
noncomputable def Gb : BasedCategory.ofFunctor p ⟶ BasedCategory.ofFunctor (forget (ps p)) :=
  { toFunctor := G p
    w := rfl }

noncomputable def cIso1 : Gb p ≫ Eb p ≅ 𝟙 (BasedCategory.ofFunctor p) :=
  BasedNatIso.mkNatIso (F := Gb p ≫ Eb p) (G := 𝟙 (BasedCategory.ofFunctor p))
    (NatIso.ofComponents (fun a => Iso.refl a) (fun {a b} φ => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact E_Gm p φ))
    (fun a => IsHomLift.id (p := p) (R := p.obj a) (a := a) rfl)

lemma v1 {S : C} (a : Fiber p S) : p.IsHomLift (eqToHom a.2.symm) (𝟙 (ob p a)) := by
  obtain ⟨a, rfl⟩ := a
  exact IsHomLift.id (p := p) (R := p.obj a) (a := a) rfl

lemma v2 {S : C} (a : Fiber p S) : p.IsHomLift (eqToHom a.2) (𝟙 (ob p a)) := by
  obtain ⟨a, rfl⟩ := a
  exact IsHomLift.id (p := p) (R := p.obj a) (a := a) rfl

/-- The unit isomorphism from X to G (E X). -/
noncomputable def uh (X : (ps p).CoGrothendieck) : X ⟶ Go p (ob p (S := X.base) X.fiber) :=
  ⟨eqToHom (X.fiber : Fiber p X.base).2.symm, lftE p (eqToHom (X.fiber : Fiber p X.base).2.symm) (fo p X.fiber.1) X.fiber (𝟙 X.fiber.1) (v1 p X.fiber)⟩

lemma uh_E (X : (ps p).CoGrothendieck) : Em p (uh p X) = 𝟙 (ob p (S := X.base) X.fiber) :=
  lftE_l p (eqToHom (X.fiber : Fiber p X.base).2.symm) (fo p X.fiber.1) X.fiber (𝟙 X.fiber.1) (v1 p X.fiber)

noncomputable def ui (X : (ps p).CoGrothendieck) : Go p (ob p (S := X.base) X.fiber) ⟶ X :=
  ⟨eqToHom (X.fiber : Fiber p X.base).2, lftE p (eqToHom (X.fiber : Fiber p X.base).2) X.fiber (fo p X.fiber.1) (𝟙 X.fiber.1) (v2 p X.fiber)⟩

lemma ui_E (X : (ps p).CoGrothendieck) : Em p (ui p X) = 𝟙 (ob p (S := X.base) X.fiber) :=
  lftE_l p (eqToHom (X.fiber : Fiber p X.base).2) X.fiber (fo p X.fiber.1) (𝟙 X.fiber.1) (v2 p X.fiber)

lemma Em_comp {X Y Z : (ps p).CoGrothendieck} (f : X ⟶ Y) (g : Y ⟶ Z) : Em p (f ≫ g) = Em p f ≫ Em p g := (E p).map_comp f g
lemma Em_id (X : (ps p).CoGrothendieck) : Em p (𝟙 X) = 𝟙 _ := (E p).map_id X

noncomputable def uIso (X : (ps p).CoGrothendieck) : X ≅ Go p (ob p (S := X.base) X.fiber) where
  hom := uh p X
  inv := ui p X
  hom_inv_id := Em_ext p _ _ (ee (Ew p X).symm (Ew p X)) (by
    rw [Em_comp, uh_E, ui_E, Em_id]
    exact Category.comp_id _)
  inv_hom_id := Em_ext p _ _ (ee (Ew p X) (Ew p X).symm) (by
    rw [Em_comp, uh_E, ui_E, Em_id]
    exact Category.comp_id _)

lemma nat_aux0 {a b : D} {R S : C} (f : R ⟶ S) (φ : a ⟶ b) (h : p.IsHomLift f φ) (h1 : p.obj a = R) (h2 : p.obj b = S) :
    f ≫ eqToHom h2.symm = eqToHom h1.symm ≫ p.map φ := by
  rw [IsHomLift.fac' p f φ]
  simp

lemma nat_aux {X Y : (ps p).CoGrothendieck} (f : X ⟶ Y) : f ≫ uh p Y = uh p X ≫ Gm p (Em p f) := by
  refine Em_ext p _ _ ?_ ?_
  · exact nat_aux0 p f.base (Em p f) (Em_lift p f) (Ew p X) (Ew p Y)
  · rw [Em_comp, Em_comp, uh_E, uh_E, E_Gm]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

noncomputable def uIso1 : 𝟙 (BasedCategory.ofFunctor (forget (ps p))) ≅ Eb p ≫ Gb p :=
  BasedNatIso.mkNatIso (F := 𝟙 (BasedCategory.ofFunctor (forget (ps p)))) (G := Eb p ≫ Gb p)
    (NatIso.ofComponents (fun X => uIso p X) (fun {X Y} f => nat_aux p f))
    (fun X => IsHomLift.of_fac (forget (ps p)) _ _ rfl (Ew p X) (ee3 rfl (Ew p X).symm (Ew p X)))

noncomputable def theEquiv : Bicategory.Equivalence (BasedCategory.ofFunctor p) (BasedCategory.ofFunctor (forget (ps p))) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (cIso1 p).symm (uIso1 p).symm

end ps

lemma groupoid_of {X Y : Type*} [Category* X] [Category* Y] (F : X ⥤ Y) [F.Full] [F.Faithful] (h : IsGroupoid Y) : IsGroupoid X :=
  ⟨fun f => haveI := h.all_isIso (F.map f); isIso_of_reflects_iso f F⟩

lemma part1 (C : Type u) [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, u}) (h : ∀ S : C, IsGroupoid (F.obj ⟨op S⟩)) :
    FiberedInGroupoids (Pseudofunctor.CoGrothendieck.forget F) :=
  ⟨inferInstance, fun S => groupoid_of (Fiber.inducedFunctor (Pseudofunctor.CoGrothendieck.comp_const F S)).inv (h S)⟩

lemma part2 (C : Type u) [Category.{v} C] (D : Type u) [Category.{v} D] (p : D ⥤ C) (_ : p.IsFibered) :
      ∃ F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, u},
        Nonempty (Bicategory.Equivalence (BasedCategory.ofFunctor p) (BasedCategory.ofFunctor (Pseudofunctor.CoGrothendieck.forget F))) ∧
        (FiberedInGroupoids p → ∀ S : C, IsGroupoid (F.obj ⟨op S⟩)) :=
  ⟨ps p, ⟨theEquiv p⟩, fun h S => h.2 S⟩
end Aux339537

namespace Aux339537
open OMA.S_mo_339537 CategoryTheory Functor Opposite IsHomLift
universe v u

section grp
variable {G H : Type u} [Group G] [Group H] (φ : G →* H)

lemma lift_iff {a b : SingleObj G} (h : φ.toFunctor.obj a ⟶ φ.toFunctor.obj b) (g : a ⟶ b) : φ.toFunctor.IsHomLift h g ↔ φ g = h := by
  constructor
  · intro _
    exact (eq_of_isHomLift φ.toFunctor h g).symm
  · rintro rfl
    exact inferInstanceAs (φ.toFunctor.IsHomLift (φ.toFunctor.map g) g)

instance isoG {a b : SingleObj G} (g : a ⟶ b) : IsIso g :=
  ⟨(show G from g)⁻¹, mul_inv_cancel_comm_assoc' g, by exact mul_inv_cancel (show G from g)⟩
where mul_inv_cancel_comm_assoc' (g : G) : g⁻¹ * g = 1 := inv_mul_cancel g

lemma fib_iff : FiberedInGroupoids φ.toFunctor ↔ Function.Surjective φ := by
  constructor
  · rintro ⟨h, -⟩ y
    let f : SingleObj.star H ⟶ SingleObj.star H := y
    obtain ⟨b, ψ, hψ⟩ := IsPreFibered.exists_isCartesian φ.toFunctor (a := SingleObj.star G) (S := SingleObj.star H) rfl f
    exact ⟨ψ, (lift_iff φ (a := b) (b := SingleObj.star G) f ψ).1 hψ.toIsHomLift⟩
  · intro h
    refine ⟨IsFibered.of_exists_isStronglyCartesian fun a R f => ?_, fun S => ⟨fun {a b} g => ?_⟩⟩
    · obtain ⟨g, hg⟩ := h f
      let g' : SingleObj.star G ⟶ a := g
      haveI : φ.toFunctor.IsHomLift (R := R) f g' := (lift_iff φ (a := SingleObj.star G) (b := a) f g').2 hg
      exact ⟨SingleObj.star G, g', inferInstance⟩
    · haveI := g.2
      let k : b.1 ⟶ a.1 := inv g.1
      haveI : φ.toFunctor.IsHomLift (𝟙 S) k := inferInstance
      exact ⟨⟨k, inferInstance⟩, Subtype.ext (IsIso.hom_inv_id g.1), Subtype.ext (IsIso.inv_hom_id g.1)⟩

lemma split_iff : HasSplitting φ.toFunctor ↔ ∃ s : H →* G, φ.comp s = MonoidHom.id H := by
  have hs : ∀ (S : SingleObj H) (a b : Fiber φ.toFunctor S), a = b := fun S a b => Subtype.ext rfl
  constructor
  · rintro ⟨o, l, hc, h1, h2⟩
    let a : Fiber φ.toFunctor (SingleObj.star H) := ⟨SingleObj.star G, rfl⟩
    let s : H → G := fun h => l (R := SingleObj.star H) (S := SingleObj.star H) h a
    have e : ∀ {x y : SingleObj G} (h : x = y), (eqToHom h : G) = 1 := by rintro x y rfl; rfl
    refine ⟨{ toFun := s, map_one' := ?_, map_mul' := ?_ }, ?_⟩
    · obtain ⟨h, h'⟩ := h1 a
      exact h'.trans (e _)
    · intro x y
      obtain ⟨h, h'⟩ := h2 (R := SingleObj.star H) (S := SingleObj.star H) (T := SingleObj.star H) y x a
      have h3 : s (x * y) = (s x * l (R := SingleObj.star H) (S := SingleObj.star H) y (o x a)) * (eqToHom (congrArg Subtype.val h) : G) := h'
      rw [h3, e, mul_one, hs _ (o x a) a]
    · ext x
      exact (lift_iff φ (a := (o (R := SingleObj.star H) (S := SingleObj.star H) x a).1) (b := SingleObj.star G) x (s x)).1
        (hc (R := SingleObj.star H) (S := SingleObj.star H) x a).toIsHomLift
  · rintro ⟨s, hs'⟩
    have hs2 : ∀ x, φ (s x) = x := fun x => DFunLike.congr_fun hs' x
    refine ⟨fun {R S} f a => ⟨SingleObj.star G, rfl⟩, fun {R S} f a => s f, ?_, ?_, ?_⟩
    · intro R S f a
      haveI : φ.toFunctor.IsHomLift (R := R) (S := S) (a := SingleObj.star G) (b := a.1) f (s f) :=
        (lift_iff φ (a := SingleObj.star G) (b := a.1) f (s f)).2 (hs2 f)
      infer_instance
    · intro S a
      exact ⟨Subtype.ext rfl, map_one s⟩
    · intro R S T g f a
      refine ⟨rfl, ?_⟩
      exact (map_mul s f g).trans (mul_one _).symm
end grp

lemma ex : ∃ φ : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2), FiberedInGroupoids φ.toFunctor ∧ ¬ HasSplitting φ.toFunctor := by
  let φ := AddMonoidHom.toMultiplicative (ZMod.castHom (show 2 ∣ 4 from ⟨2, rfl⟩) (ZMod 2)).toAddMonoidHom
  refine ⟨φ, (fib_iff φ).2 ?_, fun h => ?_⟩
  · exact ZMod.castHom_surjective (show 2 ∣ 4 from ⟨2, rfl⟩)
  · obtain ⟨s, hs⟩ := (split_iff φ).1 h
    have h1 : (s (Multiplicative.ofAdd 1)).toAdd + (s (Multiplicative.ofAdd 1)).toAdd = 0 := by
      rw [← toAdd_mul, ← map_mul]
      have : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
      rw [this, map_one, toAdd_one]
    have h2 : ZMod.castHom (show 2 ∣ 4 from ⟨2, rfl⟩) (ZMod 2) (s (Multiplicative.ofAdd 1)).toAdd = 1 :=
      congrArg Multiplicative.toAdd (DFunLike.congr_fun hs (Multiplicative.ofAdd 1))
    generalize (s (Multiplicative.ofAdd 1)).toAdd = x at h1 h2
    revert x
    decide
end Aux339537

open OMA.S_mo_339537 Aux339537 in
theorem OMA.solution : type_of% @OMA.S_mo_339537.main :=
  ⟨part1, part2, fun G H _ _ φ => ⟨fib_iff φ, split_iff φ⟩, ex⟩
