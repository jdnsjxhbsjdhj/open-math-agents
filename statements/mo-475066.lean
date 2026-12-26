import Mathlib

/-!
# Generalized operads in ordinary category theory are families of symmetric multicategories

Source: https://mathoverflow.net/questions/475066

The post asks for the classical antecedent of the generalized infinity-operads of Lurie (Higher Algebra, Section 2.3.2). The theorem carries out the definition for ordinary
categories O with a functor p to finite pointed sets and identifies the structure.
1. The objects over the pointed set <0> form a reflective subcategory O_0 of O.
2. For each object c of O_0, the objects x with a cocartesian morphism x -> c, with the morphisms over c, form an ordinary operad, that is, the category of operators of
   a symmetric multicategory. So a generalized operad is a family of symmetric multicategories indexed by the category O_0, together with the
   operations that lie over the nonidentity morphisms of O_0.
3. A generalized operad is an operad exactly when O_0 is equivalent to the point: it is nonempty and all its morphism sets have exactly one element.
4. Every category C occurs as an index: the projection C x Fin_* -> Fin_* is a generalized operad, whose fibre over <0> is C.
All conditions are stated up to isomorphism in the base, so p need not be an isofibration.
-/

namespace OMA.S_mo_475066

open CategoryTheory Limits

universe v u

/-- The category Fin_* of finite pointed sets, written with partial maps: the object I stands for the pointed set I ⊔ {*}, and none stands for the base point. -/
structure FinStar where
  I : Type
  fin : Finite I

instance : Category FinStar where
  Hom X Y := X.I → Option Y.I
  id X := some
  comp f g := fun i => (f i).bind g
  id_comp f := rfl
  comp_id f := funext fun i => by cases f i <;> rfl
  assoc f g h := funext fun i => Option.bind_assoc (f i) g h

/-- The value of a map of finite pointed sets. -/
def FinStar.ap {X Y : FinStar} (f : X ⟶ Y) (i : X.I) : Option Y.I := f i

/-- Inert maps: every element of the target other than the base point has exactly one preimage. -/
def Inert {X Y : FinStar} (f : X ⟶ Y) : Prop := ∀ j : Y.I, ∃! i : X.I, FinStar.ap f i = some j

/-- The inert map to a one-element set that sends i to its element and the rest to the base point. -/
def IsRho {X Y : FinStar} (f : X ⟶ Y) (i : X.I) : Prop :=
  Inert f ∧ (∃ j, FinStar.ap f i = some j) ∧ ∀ i', i' ≠ i → FinStar.ap f i' = none

/-- A commutative square of inert maps from X to Y, Y' and then to K for which the map from the pushout of the sets of elements to X is
bijective: each element of X survives in Y or in Y', and the elements that survive in both are those that survive in K. -/
def SegalSquare {X Y Y' K : FinStar} (f : X ⟶ Y) (f' : X ⟶ Y') (g : Y ⟶ K) (g' : Y' ⟶ K) : Prop :=
  Inert f ∧ Inert f' ∧ Inert g ∧ Inert g' ∧ f ≫ g = f' ≫ g' ∧
    (∀ i, FinStar.ap f i ≠ none ∨ FinStar.ap f' i ≠ none) ∧ ∀ i, FinStar.ap f i ≠ none → FinStar.ap f' i ≠ none → FinStar.ap (f ≫ g) i ≠ none

section
variable {O : Type u} [Category.{v} O] (p : O ⥤ FinStar)

/-- The morphism φ is p-cocartesian. -/
def Cocart {x y : O} (φ : x ⟶ y) : Prop :=
  ∀ {z : O} (g : x ⟶ z) (h : p.obj y ⟶ p.obj z), p.map φ ≫ h = p.map g → ∃! χ : y ⟶ z, p.map χ = h ∧ φ ≫ χ = g

/-- Inert maps have cocartesian lifts (up to an isomorphism in the base). -/
def HasInertLifts : Prop :=
  ∀ (x : O) (J : FinStar) (f : p.obj x ⟶ J), Inert f → ∃ (y : O) (e : p.obj y ≅ J) (φ : x ⟶ y), p.map φ ≫ e.hom = f ∧ Cocart p φ

/-- Generalized operads, the definition of the post for ordinary categories. The second condition says that the fibres over a Segal square form a pullback square (on objects;
on morphisms this is part of the third), and the third says that squares of cocartesian morphisms over Segal squares are p-limits. -/
def IsGeneralizedOperad : Prop :=
  HasInertLifts p ∧
  (∀ {y y' k : O} (ψ : y ⟶ k) (ψ' : y' ⟶ k), Cocart p ψ → Cocart p ψ' → ∀ (X : FinStar) (f : X ⟶ p.obj y) (f' : X ⟶ p.obj y'),
    SegalSquare f f' (p.map ψ) (p.map ψ') →
    ∃ (x : O) (e : p.obj x ≅ X) (φ : x ⟶ y) (φ' : x ⟶ y'), Cocart p φ ∧ Cocart p φ' ∧ p.map φ = e.hom ≫ f ∧ p.map φ' = e.hom ≫ f' ∧ φ ≫ ψ = φ' ≫ ψ') ∧
  (∀ {x y y' k : O} (φ : x ⟶ y) (φ' : x ⟶ y') (ψ : y ⟶ k) (ψ' : y' ⟶ k), Cocart p φ → Cocart p φ' → Cocart p ψ → Cocart p ψ' → φ ≫ ψ = φ' ≫ ψ' →
    SegalSquare (p.map φ) (p.map φ') (p.map ψ) (p.map ψ') →
    ∀ {z : O} (a : z ⟶ y) (a' : z ⟶ y') (h : p.obj z ⟶ p.obj x), a ≫ ψ = a' ≫ ψ' → h ≫ p.map φ = p.map a → h ≫ p.map φ' = p.map a' →
      ∃! c : z ⟶ x, p.map c = h ∧ c ≫ φ = a ∧ c ≫ φ' = a')

/-- Operads, for ordinary categories: these are the categories of operators of symmetric multicategories. The fibre over a finite set is the product of copies of the fibre over the point,
and morphisms into an object are families of morphisms into its components. -/
def IsOperad : Prop :=
  HasInertLifts p ∧
  (∀ (X : FinStar) (y : X.I → O) (f : ∀ i, X ⟶ p.obj (y i)), (∀ i, IsRho (f i) i) →
    ∃ (x : O) (e : p.obj x ≅ X) (φ : ∀ i, x ⟶ y i), ∀ i, Cocart p (φ i) ∧ p.map (φ i) = e.hom ≫ f i) ∧
  (∀ (x : O) (y : (p.obj x).I → O) (φ : ∀ i, x ⟶ y i), (∀ i, Cocart p (φ i) ∧ IsRho (p.map (φ i)) i) →
    ∀ {z : O} (a : ∀ i, z ⟶ y i) (h : p.obj z ⟶ p.obj x), (∀ i, h ≫ p.map (φ i) = p.map (a i)) →
      ∃! c : z ⟶ x, p.map c = h ∧ ∀ i, c ≫ φ i = a i)

/-- The objects over the pointed set with the base point only. -/
def OverZero : ObjectProperty O := fun x => IsEmpty (p.obj x).I

/-- The member of the family at an object c over zero: objects x with a cocartesian morphism to c, and morphisms over c. -/
abbrev Member (c : O) := ObjectProperty.FullSubcategory (fun x : Over c => Cocart p x.hom)

/-- The projection of a member of the family to finite pointed sets. -/
def memberProj (c : O) : Member p c ⥤ FinStar := ObjectProperty.ι _ ⋙ Over.forget c ⋙ p
end

theorem main :
    (∀ (O : Type u) [Category.{v} O] (p : O ⥤ FinStar), IsGeneralizedOperad p →
      (OverZero p).ι.IsRightAdjoint ∧
      (∀ c : O, OverZero p c → IsOperad (memberProj p c)) ∧
      (IsOperad p ↔ (∃ c : O, OverZero p c) ∧ ∀ c d : O, OverZero p c → OverZero p d → Nonempty (Unique (c ⟶ d)))) ∧
    (∀ (C : Type u) [Category.{v} C], IsGeneralizedOperad (CategoryTheory.Prod.snd C FinStar)) := by
  sorry

end OMA.S_mo_475066
