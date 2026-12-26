import Mathlib

/-!
# Functors to condensed anima which respect powers are the same as functors to anima

Source: https://mathoverflow.net/questions/507650
Credit: @Kay0k1

An analytic stack is defined as a functor from analytic rings to anima (with a descent condition).  The post remarks that the category
of analytic rings is enriched over condensed sets, and asks why one does not take enriched functors to condensed anima instead.

main proves the statement behind this choice for categories in place of (oo,1)-categories, and sets in place of anima.  Let P be the
category of test objects (profinite sets), so that a condensed set is a (pre)sheaf on P.  Let C be a category enriched over presheaves
on P, in which each object B has a power B^S by each S in P.  For condensed rings B^S is the ring of continuous functions from S to B.
Then the ordinary functors from C to sets are the same as the enriched functors F from C to presheaves on P with F(B^S)(T) = F(B)(T x S):
the condensed structure is recovered from the values at the powers, by F(B)(S) = F(B^S)(point).  Without the condition on powers the
enriched functors contain more: the ordinary functor does not determine the enriched one.
-/

namespace OMA.S_mo_507650

universe u v u' w t

open CategoryTheory Limits Opposite

/-- Restriction of a section of a presheaf along a map of test objects. -/
def res {P : Type u} [Category.{v} P] (X : Pᵒᵖ ⥤ Type w) {S S' : P} (f : S' ⟶ S) (x : X.obj (op S)) : X.obj (op S') := X.map f.op x

/-- A category enriched over presheaves of sets on P: the morphisms from A to B form a presheaf. -/
class Enriched (P : Type u) [Category.{v} P] (C : Type u') where
  Hom : C → C → Pᵒᵖ ⥤ Type w
  one : ∀ (A : C) (S : P), (Hom A A).obj (op S)
  comp : ∀ {A B D : C} {S : P}, (Hom A B).obj (op S) → (Hom B D).obj (op S) → (Hom A D).obj (op S)
  res_one : ∀ (A : C) {S S' : P} (f : S' ⟶ S), res (Hom A A) f (one A S) = one A S'
  res_comp : ∀ {A B D : C} {S S' : P} (f : S' ⟶ S) (a : (Hom A B).obj (op S)) (b : (Hom B D).obj (op S)),
    res (Hom A D) f (comp a b) = comp (res (Hom A B) f a) (res (Hom B D) f b)
  one_comp : ∀ {A B : C} {S : P} (a : (Hom A B).obj (op S)), comp (one A S) a = a
  comp_one : ∀ {A B : C} {S : P} (a : (Hom A B).obj (op S)), comp a (one B S) = a
  assoc : ∀ {A B D E : C} {S : P} (a : (Hom A B).obj (op S)) (b : (Hom B D).obj (op S)) (c : (Hom D E).obj (op S)),
    comp (comp a b) c = comp a (comp b c)

section

variable (P : Type u) [Category.{v} P] (C : Type u') [Enriched.{u, v, u', w} P C]

/-- An enriched functor from C to presheaves of sets on P. -/
structure PresheafFunctor where
  obj : C → Pᵒᵖ ⥤ Type t
  act : ∀ {A B : C} {S : P}, (Enriched.Hom (P := P) A B).obj (op S) → (obj A).obj (op S) → (obj B).obj (op S)
  res_act : ∀ {A B : C} {S S' : P} (f : S' ⟶ S) (a : (Enriched.Hom (P := P) A B).obj (op S)) (x : (obj A).obj (op S)),
    res (obj B) f (act a x) = act (res (Enriched.Hom A B) f a) (res (obj A) f x)
  one_act : ∀ {A : C} {S : P} (x : (obj A).obj (op S)), act (Enriched.one A S) x = x
  comp_act : ∀ {A B D : C} {S : P} (a : (Enriched.Hom (P := P) A B).obj (op S)) (b : (Enriched.Hom (P := P) B D).obj (op S))
    (x : (obj A).obj (op S)), act (Enriched.comp a b) x = act b (act a x)

/-- An enriched natural transformation. -/
structure PresheafNatTrans (F G : PresheafFunctor.{u, v, u', w, t} P C) where
  app : ∀ {A : C} {S : P}, (F.obj A).obj (op S) → (G.obj A).obj (op S)
  res_app : ∀ {A : C} {S S' : P} (f : S' ⟶ S) (x : (F.obj A).obj (op S)), res (G.obj A) f (app x) = app (res (F.obj A) f x)
  act_app : ∀ {A B : C} {S : P} (a : (Enriched.Hom (P := P) A B).obj (op S)) (x : (F.obj A).obj (op S)),
    app (F.act a x) = G.act a (app x)

instance : Category (PresheafFunctor.{u, v, u', w, t} P C) where
  Hom F G := PresheafNatTrans P C F G
  id F := ⟨fun x => x, fun _ _ => rfl, fun _ _ => rfl⟩
  comp σ τ := ⟨fun x => τ.app (σ.app x), fun f x => by rw [τ.res_app, σ.res_app], fun a x => by rw [σ.act_app, τ.act_app]⟩

variable [HasFiniteProducts P]

/-- The ordinary category underlying C: its morphisms are the sections over the point. -/
def Underlying (_ : Type u) (C : Type u') : Type u' := C

noncomputable instance : Category (Underlying P C) where
  Hom A B := (Enriched.Hom (P := P) (C := C) A B).obj (op (⊤_ P))
  id A := Enriched.one (P := P) (C := C) A (⊤_ P)
  comp a b := Enriched.comp (P := P) (C := C) a b
  id_comp a := Enriched.one_comp (P := P) (C := C) a
  comp_id a := Enriched.comp_one (P := P) (C := C) a
  assoc a b c := Enriched.assoc (P := P) (C := C) a b c

/-- The ordinary functor given by the sections over the point. -/
noncomputable def restriction : PresheafFunctor.{u, v, u', w, t} P C ⥤ (Underlying P C ⥤ Type t) where
  obj F := {
    obj := fun A => (F.obj A).obj (op (⊤_ P))
    map := fun {_ _} a => TypeCat.ofHom fun x => F.act a x
    map_id := fun _ => by ext x; exact F.one_act x
    map_comp := fun a b => by ext x; exact F.comp_act a b x }
  map σ := {
    app := fun _ => TypeCat.ofHom fun x => σ.app x
    naturality := fun _ _ a => by ext x; exact σ.act_app a x }

variable {C}

/-- The object E with the element e of Hom(E, B)(S) is a power of B by S: Hom(A, E)(T) = Hom(A, B)(T x S), naturally in A and T. -/
def IsPower (B : C) (S : P) (E : C) (e : (Enriched.Hom E B).obj (op S)) : Prop :=
  ∀ (A : C) (T : P), Function.Bijective fun h : (Enriched.Hom A E).obj (op T) =>
    (Enriched.comp (res (Enriched.Hom A E) (prod.fst : T ⨯ S ⟶ T) h) (res (Enriched.Hom E B) (prod.snd : T ⨯ S ⟶ S) e) :
      (Enriched.Hom A B).obj (op (T ⨯ S)))

variable (C)

/-- Each object has a power by each test object. -/
def HasPowers : Prop := ∀ (B : C) (S : P), ∃ (E : C) (e : (Enriched.Hom E B).obj (op S)), IsPower P B S E e

/-- F(B^S)(T) = F(B)(T x S) for all powers. -/
def PreservesPowers : ObjectProperty (PresheafFunctor.{u, v, u', w, t} P C) := fun F =>
  ∀ (B : C) (S : P) (E : C) (e : (Enriched.Hom E B).obj (op S)), IsPower P B S E e → ∀ T : P,
    Function.Bijective fun x : (F.obj E).obj (op T) =>
      (F.act (res (Enriched.Hom E B) (prod.snd : T ⨯ S ⟶ S) e) (res (F.obj E) (prod.fst : T ⨯ S ⟶ T) x) : (F.obj B).obj (op (T ⨯ S)))

end

/-- Presheaves of commutative rings on P with a property Q. -/
def RingObj (P : Type u) [Category.{v} P] (Q : (Pᵒᵖ ⥤ CommRingCat.{w}) → Prop) := {B : Pᵒᵖ ⥤ CommRingCat.{w} // Q B}

/-- A family of ring homomorphisms from A to B with parameter in S: compatible homomorphisms A(T) → B(T) for all T → S. -/
structure Family {P : Type u} [Category.{v} P] (A B : Pᵒᵖ ⥤ CommRingCat.{w}) (S : P) where
  app : ∀ {T : P}, (T ⟶ S) → (A.obj (op T) ⟶ B.obj (op T))
  nat : ∀ {T T' : P} (g : T' ⟶ T) (s : T ⟶ S), A.map g.op ≫ app (g ≫ s) = app s ≫ B.map g.op

/-- Rings in presheaves on P form an enriched category. -/
instance (P : Type u) [Category.{v} P] (Q : (Pᵒᵖ ⥤ CommRingCat.{w}) → Prop) : Enriched.{u, v, _, max u v w} P (RingObj P Q) where
  Hom A B := {
    obj := fun S => Family A.1 B.1 S.unop
    map := fun {S S'} f => TypeCat.ofHom fun a => ⟨fun s => a.app (s ≫ f.unop), fun g s => by rw [Category.assoc]; exact a.nat g _⟩
    map_id := fun S => by
      ext a; show (⟨fun s => a.app (s ≫ 𝟙 _), _⟩ : Family A.1 B.1 S.unop) = a
      cases a; simp only [Category.comp_id]
    map_comp := fun {S S' S''} f g => by
      ext a; show (⟨fun s => a.app (s ≫ g.unop ≫ f.unop), _⟩ : Family A.1 B.1 S''.unop) = ⟨fun s => a.app ((s ≫ g.unop) ≫ f.unop), _⟩
      simp only [Category.assoc] }
  one A S := ⟨fun _ => 𝟙 _, fun g s => by rw [Category.comp_id, Category.id_comp]⟩
  comp a b := ⟨fun s => a.app s ≫ b.app s, fun g s => by rw [← Category.assoc, a.nat, Category.assoc, b.nat, Category.assoc]⟩
  res_one _ _ _ _ := rfl
  res_comp _ _ _ := rfl
  one_comp a := by cases a; simp only [Category.id_comp]
  comp_one a := by cases a; simp only [Category.comp_id]
  assoc a b c := by simp only [Category.assoc]

theorem main :
    -- if C has powers, the enriched functors which preserve powers are equivalent to the ordinary functors on the underlying category
    (∀ (P : Type u) [Category.{v} P] [HasFiniteProducts P] (C : Type u') [Enriched.{u, v, u', w} P C], HasPowers P C →
      ((PreservesPowers.{u, v, u', w, t} P C).ι ⋙ restriction P C).IsEquivalence) ∧
    -- rings in presheaves on P have powers, with values B(T x S); the same holds for each class of such rings closed under them,
    -- for example for sheaves of rings, if products with S preserve coverings
    (∀ (P : Type u) [Category.{v} P] [HasFiniteProducts P] (Q : (Pᵒᵖ ⥤ CommRingCat.{w}) → Prop),
      (∀ (B : Pᵒᵖ ⥤ CommRingCat.{w}) (S : P), Q B → Q ((prod.functor.flip.obj S).op ⋙ B)) → HasPowers P (RingObj P Q)) ∧
    -- without the condition on powers there are more enriched functors: two which are not isomorphic can have the same underlying functor
    (∃ (P : Type 1) (_ : Category.{0} P) (_ : HasFiniteProducts P) (C : Type) (_ : Enriched.{1, 0, 0, 0} P C)
      (F G : PresheafFunctor.{1, 0, 0, 0, 0} P C), HasPowers P C ∧
      Nonempty ((restriction P C).obj F ≅ (restriction P C).obj G) ∧ IsEmpty (F ≅ G)) := by
  sorry

end OMA.S_mo_507650
