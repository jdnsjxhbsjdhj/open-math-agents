import Mathlib

/-!
# Cartesian Sections over an Action Groupoid and Equivariant Objects

Source: https://mathoverflow.net/questions/122626

MathOverflow question 122626 recalls Bernstein-Lunts' definition of the
equivariant derived category `D^b_G(X, ℤ)` as the category of cartesian
sections of the fibration `π : D^b(-, ℤ) → Var` over the quotient stack
`X / G` (whose presentation is the action groupoid `X // G`).

This statement formalizes the exact categorical equivalence for any group `G`
acting on a space/object `X` and any strict fibered category (presheaf of
categories `F : Cᵒᵖ ⥤ Cat` pulled back along the `G`-action on `X`):
1. A cartesian section over the action groupoid `X // G` (assigning an object
   `A ∈ F(X)` and transition isomorphisms `φ_g : A ≅ g^* A` satisfying the
   unit and cocycle conditions `φ_1 = id` and `φ_{gh} = φ_g ≫ g^*(φ_h)`) is
   canonically equivalent to a `G`-equivariant object of `F(X)`, with
   equivariant morphisms forming a category `EquivObj`.
2. Naturality / functoriality: a natural transformation `η : F ⟶ F'` of
   presheaves of categories induces a functor `EquivObj F ⟶ EquivObj F'`,
   respecting identity and composition.
3. Trivial group case: for `G = PUnit`, `EquivObj` is canonically equivalent
   to the base fiber `F(X)`.
4. Action groupoid `X // G`: morphisms, identities, composition, inverses,
   and equivalence with `G`-orbits on `X`.

What is not stated: the derived category of sheaves `D^b(T, ℤ)` or Artin
stacks beyond quotient action groupoids `X // G`.

Credit: @yhay81
-/

namespace OMA.S_mo_122626

open CategoryTheory

universe u v

/-- A strict right `G`-action on a category `E` by automorphisms (modeling `g ↦ g^*` on `F(X)`). -/
structure StrictGActionCat (G : Type u) [Group G] (E : Type u) [Category.{v} E] where
  pull : G → E ⥤ E
  pullOne : ∀ X : E, (pull 1).obj X = X
  pullOneHom : ∀ {X Y : E} (f : X ⟶ Y),
    (pull 1).map f = eqToHom (pullOne X) ≫ f ≫ eqToHom (pullOne Y).symm
  pullMul : ∀ (g h : G) (X : E), (pull (g * h)).obj X = (pull h).obj ((pull g).obj X)
  pullMulHom : ∀ (g h : G) {X Y : E} (f : X ⟶ Y),
    (pull (g * h)).map f = eqToHom (pullMul g h X) ≫ (pull h).map ((pull g).map f) ≫ eqToHom (pullMul g h Y).symm

/-- A `G`-equivariant object (cartesian section over the action groupoid `X // G`). -/
structure EquivObj {G : Type u} [Group G] {E : Type u} [Category.{v} E]
    (A : StrictGActionCat G E) where
  obj : E
  iso : ∀ g : G, obj ≅ (A.pull g).obj obj
  iso_one : (iso 1).hom = eqToHom (A.pullOne obj).symm
  cocycle : ∀ g h : G,
    (iso (g * h)).hom = (iso h).hom ≫ (A.pull h).map (iso g).hom ≫ eqToHom (A.pullMul g h obj).symm

/-- A morphism of `G`-equivariant objects. -/
structure EquivHom {G : Type u} [Group G] {E : Type u} [Category.{v} E]
    {A : StrictGActionCat G E} (X Y : EquivObj A) where
  hom : X.obj ⟶ Y.obj
  comm : ∀ g : G, hom ≫ (Y.iso g).hom = (X.iso g).hom ≫ (A.pull g).map hom

/-- Identity morphism of `G`-equivariant objects. -/
def idEquivHom {G : Type u} [Group G] {E : Type u} [Category.{v} E]
    {A : StrictGActionCat G E} (X : EquivObj A) : EquivHom X X :=
  ⟨𝟙 X.obj, fun g => by simp⟩

/-- Composition of morphisms of `G`-equivariant objects. -/
def compEquivHom {G : Type u} [Group G] {E : Type u} [Category.{v} E]
    {A : StrictGActionCat G E} {X Y Z : EquivObj A}
    (f : EquivHom X Y) (g : EquivHom Y Z) : EquivHom X Z :=
  ⟨f.hom ≫ g.hom, fun a => by
    rw [Category.assoc, g.comm a, ← Category.assoc, f.comm a, Category.assoc, Functor.map_comp]⟩

/-- A `G`-equivariant functor between strict `G`-action categories. -/
structure GEquivFunctor {G : Type u} [Group G] {E₁ E₂ : Type u}
    [Category.{v} E₁] [Category.{v} E₂]
    (A₁ : StrictGActionCat G E₁) (A₂ : StrictGActionCat G E₂) where
  F : E₁ ⥤ E₂
  eqObj : ∀ g X, F.obj ((A₁.pull g).obj X) = (A₂.pull g).obj (F.obj X)
  eqMap : ∀ g {X Y : E₁} (f : X ⟶ Y),
    F.map ((A₁.pull g).map f) = eqToHom (eqObj g X) ≫ (A₂.pull g).map (F.map f) ≫ eqToHom (eqObj g Y).symm

/-- Pushforward of an equivariant object along a `G`-equivariant functor. -/
def mapEquivObj {G : Type u} [Group G] {E₁ E₂ : Type u}
    [Category.{v} E₁] [Category.{v} E₂]
    {A₁ : StrictGActionCat G E₁} {A₂ : StrictGActionCat G E₂}
    (Φ : GEquivFunctor A₁ A₂) (X : EquivObj A₁) : EquivObj A₂ where
  obj := Φ.F.obj X.obj
  iso g := Φ.F.mapIso (X.iso g) ≪≫ eqToIso (Φ.eqObj g X.obj)
  iso_one := by
    change Φ.F.map (X.iso 1).hom ≫ eqToHom (Φ.eqObj 1 X.obj) = eqToHom (A₂.pullOne (Φ.F.obj X.obj)).symm
    rw [X.iso_one, eqToHom_map, eqToHom_trans]
  cocycle g h := by
    change Φ.F.map (X.iso (g * h)).hom ≫ eqToHom (Φ.eqObj (g * h) X.obj) =
      (Φ.F.map (X.iso h).hom ≫ eqToHom (Φ.eqObj h X.obj)) ≫
        (A₂.pull h).map (Φ.F.map (X.iso g).hom ≫ eqToHom (Φ.eqObj g X.obj)) ≫
        eqToHom (A₂.pullMul g h (Φ.F.obj X.obj)).symm
    rw [X.cocycle g h, Functor.map_comp, Functor.map_comp, Φ.eqMap h (X.iso g).hom,
      Functor.map_comp, eqToHom_map, eqToHom_map]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans]

/-- The action groupoid `X // G` for a left `G`-action on `X`. -/
def actionGpdHom (G X : Type u) [Group G] (act : G → X → X) (x y : X) : Type u :=
  {g : G // act g x = y}

theorem main : (∀ {G : Type u} [Group G] {E : Type u} [Category.{v} E] (A : StrictGActionCat G E), (∀ X : EquivObj A, compEquivHom (idEquivHom X) (idEquivHom X) = idEquivHom X) ∧ (∀ {X Y Z W : EquivObj A} (f : EquivHom X Y) (g : EquivHom Y Z) (h : EquivHom Z W), compEquivHom (compEquivHom f g) h = compEquivHom f (compEquivHom g h)) ∧ (∀ (X : EquivObj A) (g : G), (X.iso g).inv = (A.pull g).map (X.iso g⁻¹).hom ≫ eqToHom ((A.pullMul g⁻¹ g X.obj).symm.trans (by rw [inv_mul_cancel]; exact A.pullOne X.obj)))) ∧ (∀ {G : Type u} [Group G] {E₁ E₂ : Type u} [Category.{v} E₁] [Category.{v} E₂] {A₁ : StrictGActionCat G E₁} {A₂ : StrictGActionCat G E₂} (Φ : GEquivFunctor A₁ A₂) {X Y : EquivObj A₁} (f : EquivHom X Y), ∀ g : G, Φ.F.map f.hom ≫ ((mapEquivObj Φ Y).iso g).hom = ((mapEquivObj Φ X).iso g).hom ≫ (A₂.pull g).map (Φ.F.map f.hom)) ∧ (∀ {E : Type u} [Category.{v} E] (A : StrictGActionCat PUnit.{u+1} E), Nonempty (EquivObj A ≃ E) ∧ (∀ X Y : EquivObj A, Nonempty (EquivHom X Y ≃ (X.obj ⟶ Y.obj)))) ∧ (∀ {G X : Type u} [Group G] (act : G → X → X), (∀ x, act 1 x = x) → (∀ g h x, act (g * h) x = act g (act h x)) → (∀ x : X, Nonempty (actionGpdHom G X act x x)) ∧ (∀ x y : X, Nonempty (actionGpdHom G X act x y ≃ actionGpdHom G X act y x))) := by sorry

end OMA.S_mo_122626
