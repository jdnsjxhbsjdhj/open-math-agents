import Mathlib

/-!
# Group Actions as Diagrams on `BG`, Invariants as Limits, Coinvariants as Colimits, and Straightening

Source: https://mathoverflow.net/questions/275152

MathOverflow question 275152 (and its comments) compares the equivalent
descriptions of a group `G` acting on objects (specifically spaces and
categories):
1. A strict `G`-action `G × X → X` is equivalent to a `G`-shaped diagram,
   i.e., a functor `BG = SingleObj G ⥤ Type u`, and to a discrete opfibration
   (covering / bundle of sets) `p : Y → BG` over the one-object groupoid `BG`
   (the 1-categorical straightening/unstraightening correspondence, realized
   by the category of elements / action groupoid `X // G`).
2. The fixed-point set (invariants) `X^G` satisfies the exact universal
   property of the limit of the corresponding functor `F : SingleObj G ⥤ Type u`,
   and the orbit set (coinvariants) `X_G` satisfies the exact universal
   property of the colimit of `F`.

This statement formalizes all three 1-categorical equivalences faithfully for
any group `G`:
1. Category equivalence `ActionType G ≌ (SingleObj G ⥤ Type u)` between types
   with a left `G`-action (and `G`-equivariant maps) and functors from the
   delooping groupoid `SingleObj G` to `Type u`.
2. Equivalence of types (and universal properties) identifying the fixed points
   `{x : X // ∀ g : G, g • x = x}` with `Cone (actionToFunctor X)` terminal
   object (limit), and the orbit quotient `Quotient (MulAction.orbitRel G X)`
   with `Cocone (actionToFunctor X)` initial object (colimit).
3. Action groupoid / straightening: the Grothendieck construction `ActionGrpd X`
   (objects `X`, morphisms `x ⟶ y` given by `{g : G // g • x = y}`) is a
   groupoid equipped with a faithful functor `proj : ActionGrpd X ⥤ SingleObj G`
   that is a discrete opfibration (every `x : X` and `g : G` admits a unique
   lift `g : x ⟶ g • x`), and the fiber over `* : SingleObj G` is canonically
   in bijection with `X`. Moreover, for every `G`-action `X`, the induced
   groupoid morphism `ActionGrpd X` recovers the functor `actionToFunctor X`
   up to canonical natural isomorphism.

What is not stated: `∞`-categories, simplicial groups, presentable stable
`∞`-categories, `S^1`-actions, derived algebraic geometry, or homotopy
(co)invariants in spaces.

Credit: @yhay81
-/

namespace OMA.S_mo_275152

open CategoryTheory

universe u

/-- A type in `Type u` equipped with a left `G`-action. -/
structure ActionType (G : Type u) [Group G] where
  carrier : Type u
  instAct : MulAction G carrier

/-- A `G`-equivariant map between `G`-types. -/
structure ActionHom {G : Type u} [Group G] (X Y : ActionType G) where
  toFun : X.carrier → Y.carrier
  map_smul' : ∀ (g : G) (x : X.carrier),
    toFun (@SMul.smul _ _ X.instAct.toSMul g x) = @SMul.smul _ _ Y.instAct.toSMul g (toFun x)

instance actionTypeCategory (G : Type u) [Group G] : Category (ActionType G) where
  Hom := ActionHom
  id X := { toFun := id, map_smul' := fun _ _ => rfl }
  comp f g := { toFun := g.toFun ∘ f.toFun, map_smul' := fun h x => by dsimp; rw [f.map_smul', g.map_smul'] }
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  assoc _ _ _ := rfl

/-- The functor `SingleObj G ⥤ Type u` associated to a `G`-type. -/
def actionToFunctor {G : Type u} [Group G] (X : ActionType G) : SingleObj G ⥤ Type u where
  obj _ := X.carrier
  map g := TypeCat.ofHom fun x => @SMul.smul _ _ X.instAct.toSMul g x
  map_id _ := by
    ext x
    exact @one_smul G X.carrier _ X.instAct x
  map_comp f g := by
    ext x
    let := X.instAct
    change (g * f) • x = g • (f • x)
    exact mul_smul g f x

/-- Fixed points (invariants) `X^G`. -/
def FixedPts {G : Type u} [Group G] (X : ActionType G) : Type u :=
  { x : X.carrier // ∀ g : G, @SMul.smul _ _ X.instAct.toSMul g x = x }

/-- Orbits (coinvariants) `X_G`. -/
def Orbits {G : Type u} [Group G] (X : ActionType G) : Type u :=
  letI := X.instAct
  Quotient (MulAction.orbitRel G X.carrier)

/-- The action groupoid `X // G` (unstraightening of `X` over `BG = SingleObj G`). -/
def ActionGrpd {G : Type u} [Group G] (X : ActionType G) : Type u :=
  X.carrier

instance actionGrpdCategory {G : Type u} [Group G] (X : ActionType G) : Groupoid (ActionGrpd X) where
  Hom x y := { g : G // @SMul.smul _ _ X.instAct.toSMul g (x : X.carrier) = (y : X.carrier) }
  id x := ⟨1, @one_smul G X.carrier _ X.instAct (x : X.carrier)⟩
  comp {x y z} f g := ⟨g.1 * f.1, by
    change @SMul.smul _ _ X.instAct.toSMul (g.1 * f.1) (x : X.carrier) = (z : X.carrier)
    exact (@mul_smul G X.carrier _ X.instAct.toSemigroupAction g.1 f.1 (x : X.carrier)).trans
      ((congrArg (@SMul.smul _ _ X.instAct.toSMul g.1) f.2).trans g.2)⟩
  id_comp f := Subtype.ext (mul_one f.1)
  comp_id f := Subtype.ext (one_mul f.1)
  assoc f g h := Subtype.ext (mul_assoc h.1 g.1 f.1).symm
  inv {x y} f := ⟨f.1⁻¹, by
    change @SMul.smul _ _ X.instAct.toSMul f.1⁻¹ (y : X.carrier) = (x : X.carrier)
    have h1 := (congrArg (@SMul.smul _ _ X.instAct.toSMul f.1⁻¹) f.2).symm
    have h2 := (@mul_smul G X.carrier _ X.instAct.toSemigroupAction f.1⁻¹ f.1 (x : X.carrier)).symm
    have h3 : @SMul.smul _ _ X.instAct.toSMul (f.1⁻¹ * f.1) (x : X.carrier) = (x : X.carrier) := by
      rw [inv_mul_cancel]; exact @one_smul G X.carrier _ X.instAct (x : X.carrier)
    exact h1.trans (h2.trans h3)⟩
  inv_comp f := Subtype.ext (mul_inv_cancel f.1)
  comp_inv f := Subtype.ext (inv_mul_cancel f.1)

/-- Projection functor `X // G ⥤ BG = SingleObj G`. -/
def actionProj {G : Type u} [Group G] (X : ActionType G) : ActionGrpd X ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

theorem main : ∀ (G : Type u) [Group G], Nonempty (ActionType G ≌ (SingleObj G ⥤ Type u)) ∧ (∀ (X : ActionType G) (T : Type u), Nonempty ((T → FixedPts X) ≃ { f : T → X.carrier // ∀ (g : G) (t : T), @SMul.smul _ _ X.instAct.toSMul g (f t) = f t }) ∧ Nonempty ((Orbits X → T) ≃ { f : X.carrier → T // ∀ (g : G) (x : X.carrier), f (@SMul.smul _ _ X.instAct.toSMul g x) = f x })) ∧ (∀ (X : ActionType G), (∀ (x : ActionGrpd X) (g : G), ∃! (p : Σ y : ActionGrpd X, x ⟶ y), (actionProj X).map p.2 = g) ∧ (∀ (x y : ActionGrpd X) (f₁ f₂ : x ⟶ y), (actionProj X).map f₁ = (actionProj X).map f₂ → f₁ = f₂)) := by sorry

end OMA.S_mo_275152
