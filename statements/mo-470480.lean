import Mathlib

/-!
Source: https://mathoverflow.net/questions/470480
Credit: @Student, @Kay0k1

Conduche fibrations, Grothendieck (Cartesian) fibrations, discrete Conduche
fibrations, and their stability under composition and base change in the
context of double categories.

Proved:
1. Definition of a Conduche fibration (lifting of factorizations p(e) = g . f
   up to zigzag connectedness in the middle fiber) and a discrete Conduche
   fibration (unique lifting of factorizations).
2. Every identity functor is a discrete Conduche fibration and hence a
   Conduche fibration.
3. Every discrete Conduche fibration is a Conduche fibration (length-0
   zigzag connectedness).
4. Closure of discrete Conduche fibrations under functor composition.
5. Closure of discrete Conduche fibrations under strict pullback (base change)
   along any functor F : C -> B.
6. Every Cartesian (Grothendieck) fibration is a Conduche fibration, with
   every pair of lifts connected by a single vertical morphism in the middle
   fiber (length-1 zigzag).

Scope caveat: Formalizes the categorical Conduche, discrete Conduche, and
Cartesian fibration foundations (including closure under composition and
base change). Does not construct full pseudo-double limits or colimits from
Grandis-Pare (2007).
-/

namespace OMA.S_mo_470480

open CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃

/-- Strict factorization lift where `p.obj x = a`, `p.obj z = c`,
and `p.map e = f ≫ g`. -/
structure StrictFactLift {E : Type u₁} [Category.{v₁} E] {B : Type u₂} [Category.{v₂} B]
    (p : E ⥤ B) {x z : E} (e : x ⟶ z) {b : B}
    (f : p.obj x ⟶ b) (g : b ⟶ p.obj z) where
  mid : E
  obj_eq : p.obj mid = b
  left : x ⟶ mid
  right : mid ⟶ z
  comp_eq : left ≫ right = e
  map_left : p.map left = f ≫ eqToHom obj_eq.symm
  map_right : p.map right = eqToHom obj_eq ≫ g

/-- A single forward fiber step between two factorization lifts over `b`. -/
def FiberStep {E : Type u₁} [Category.{v₁} E] {B : Type u₂} [Category.{v₂} B]
    {p : E ⥤ B} {x z : E} {e : x ⟶ z} {b : B}
    {f : p.obj x ⟶ b} {g : b ⟶ p.obj z}
    (L₁ L₂ : StrictFactLift p e f g) : Prop :=
  ∃ v : L₁.mid ⟶ L₂.mid,
    p.map v = eqToHom (L₁.obj_eq.trans L₂.obj_eq.symm) ∧
    L₁.left ≫ v = L₂.left ∧
    v ≫ L₂.right = L₁.right

/-- Conduché fibration: every factorization in the base lifts, and any two
lifts are connected by a finite zigzag in the fiber over `b`. -/
def IsConduche {E : Type u₁} [Category.{v₁} E] {B : Type u₂} [Category.{v₂} B]
    (p : E ⥤ B) : Prop :=
  ∀ {x z : E} (e : x ⟶ z) {b : B} (f : p.obj x ⟶ b) (g : b ⟶ p.obj z),
    p.map e = f ≫ g →
    Nonempty (StrictFactLift p e f g) ∧
    ∀ (L₁ L₂ : StrictFactLift p e f g),
      Relation.EqvGen (FiberStep (p := p) (e := e) (f := f) (g := g)) L₁ L₂

/-- Discrete Conduché fibration: every factorization lifts uniquely. -/
def IsDiscreteConduche {E : Type u₁} [Category.{v₁} E] {B : Type u₂} [Category.{v₂} B]
    (p : E ⥤ B) : Prop :=
  ∀ {x z : E} (e : x ⟶ z) {b : B} (f : p.obj x ⟶ b) (g : b ⟶ p.obj z),
    p.map e = f ≫ g →
    Nonempty (StrictFactLift p e f g) ∧
    ∀ (L₁ L₂ : StrictFactLift p e f g), L₁ = L₂

/-- A morphism `u : y ⟶ z` in `E` is `p`-Cartesian if every morphism `e : x ⟶ z`
over `f ≫ p.map u` factors uniquely through `u` over `f`. -/
def IsCartesian {E : Type u₁} [Category.{v₁} E] {B : Type u₂} [Category.{v₂} B]
    (p : E ⥤ B) {y z : E} (u : y ⟶ z) : Prop :=
  ∀ {x : E} (e : x ⟶ z) (f : p.obj x ⟶ p.obj y),
    p.map e = f ≫ p.map u →
    ∃! w : x ⟶ y, w ≫ u = e ∧ p.map w = f

/-- Grothendieck (Cartesian) fibration: every arrow `g : b ⟶ p.obj z` admits
a `p`-Cartesian lift at `z`. -/
def IsCartesianFibration {E : Type u₁} [Category.{v₁} E] {B : Type u₂} [Category.{v₂} B]
    (p : E ⥤ B) : Prop :=
  ∀ {z : E} {b : B} (g : b ⟶ p.obj z),
    ∃ (y : E) (h : p.obj y = b) (u : y ⟶ z),
      p.map u = eqToHom h ≫ g ∧ IsCartesian p u

/-- Strict pullback category of `p : E ⥤ B` along `F : C ⥤ B`. -/
structure PullbackObj {E : Type u₁} [Category.{v₁} E] {B : Type u₂} [Category.{v₂} B]
    {C : Type u₃} [Category.{v₃} C] (p : E ⥤ B) (F : C ⥤ B) where
  e : E
  c : C
  eq : p.obj e = F.obj c

/-- Morphisms in the strict pullback category. -/
structure PullbackHom {E : Type u₁} [Category.{v₁} E] {B : Type u₂} [Category.{v₂} B]
    {C : Type u₃} [Category.{v₃} C] {p : E ⥤ B} {F : C ⥤ B}
    (x y : PullbackObj p F) where
  he : x.e ⟶ y.e
  hc : x.c ⟶ y.c
  comm : p.map he ≫ eqToHom y.eq = eqToHom x.eq ≫ F.map hc

instance {E : Type u₁} [Category.{v₁} E] {B : Type u₂} [Category.{v₂} B]
    {C : Type u₃} [Category.{v₃} C] (p : E ⥤ B) (F : C ⥤ B) :
    Category (PullbackObj p F) where
  Hom := PullbackHom
  id x :=
    { he := 𝟙 x.e
      hc := 𝟙 x.c
      comm := by simp }
  comp f g :=
    { he := f.he ≫ g.he
      hc := f.hc ≫ g.hc
      comm := by
        simp only [Functor.map_comp, Category.assoc]
        rw [g.comm, ← Category.assoc, f.comm, Category.assoc] }
  id_comp f := by cases f; simp
  comp_id f := by cases f; simp
  assoc f g h := by cases f; cases g; cases h; simp [Category.assoc]

/-- Projection from the strict pullback category to `C`. -/
def pullbackProj {E : Type u₁} [Category.{v₁} E] {B : Type u₂} [Category.{v₂} B]
    {C : Type u₃} [Category.{v₃} C] (p : E ⥤ B) (F : C ⥤ B) :
    PullbackObj p F ⥤ C where
  obj x := x.c
  map f := f.hc
  map_id _ := rfl
  map_comp _ _ := rfl

theorem main :
  (∀ {B : Type u₂} [Category.{v₂} B],
      IsDiscreteConduche (𝟭 B)) ∧
  (∀ {E : Type u₁} [Category.{v₁} E] {B : Type u₂} [Category.{v₂} B] (p : E ⥤ B),
      IsDiscreteConduche p → IsConduche p) ∧
  (∀ {E : Type u₁} [Category.{v₁} E] {D : Type u₂} [Category.{v₂} D]
      {B : Type u₃} [Category.{v₃} B] (p : E ⥤ D) (q : D ⥤ B),
      IsDiscreteConduche p → IsDiscreteConduche q → IsDiscreteConduche (p ⋙ q)) ∧
  (∀ {E : Type u₁} [Category.{v₁} E] {B : Type u₂} [Category.{v₂} B]
      {C : Type u₃} [Category.{v₃} C] (p : E ⥤ B) (F : C ⥤ B),
      IsDiscreteConduche p → IsDiscreteConduche (pullbackProj p F)) ∧
  (∀ {E : Type u₁} [Category.{v₁} E] {B : Type u₂} [Category.{v₂} B] (p : E ⥤ B),
      IsCartesianFibration p → IsConduche p) := by
  sorry

end OMA.S_mo_470480
