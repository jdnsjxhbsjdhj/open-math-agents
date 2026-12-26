import Mathlib

/-!
# Weakly Saturated Classes and Lifting Properties in 1-Categories (MO 324823)

Source: https://mathoverflow.net/q/324823
Claims live in Question body and Comment C[0]:
- Question asks about the proof of Proposition A.2.6.15 of Lurie's *Higher Topos Theory*, used to
  construct combinatorial model structures (such as the covariant model structure on simplicial sets).
- Comment C[0] points out that the Chapter 5 material invoked there is the special case of locally
  presentable / accessible `1`-categories (as developed in Adámek–Rosický), where model-structure
  constructions rely on the weakly saturated closure properties of left and right lifting classes.

Conventions mapped to Mathlib:
- In any category `𝒞 : Type u` (`[Category.{v} 𝒞]`), define the elementary lifting predicate
  `HasLift i p` (`∀ t b, t ≫ p = i ≫ b → ∃ l, i ≫ l = t ∧ l ≫ p = b`) and the induced classes
  `LLP S` and `RLP S` for `S : ∀ {X Y : 𝒞}, (X ⟶ Y) → Prop` (equivalently `MorphismProperty 𝒞`).
- We prove:
  1. Galois connection and idempotence: `LLP` and `RLP` form an antitone Galois connection
     (`S ≤ LLP T ↔ T ≤ RLP S`), hence `S ≤ LLP (RLP S)`, `T ≤ RLP (LLP T)`,
     `LLP (RLP (LLP S)) = LLP S`, and `RLP (LLP (RLP S)) = RLP S`.
  2. Weak saturation of `LLP S`: contains all isomorphisms, closed under composition, closed
     under retracts, and closed under pushouts (`IsPushout`).
  3. Dual saturation of `RLP S`: contains all isomorphisms, closed under composition, closed
     under retracts, and closed under pullbacks (`IsPullback`).
  4. Canonical weak factorization system on `Type u`: the pair `(Injective, Surjective)` satisfies
     exact orthogonality `Function.Injective f ↔ ∀ X Y (p : X → Y), Function.Surjective p → HasLiftType f p`
     and `Function.Surjective p ↔ ∀ A B (i : A → B), Function.Injective i → HasLiftType i p`.

What is not stated: the small object argument for transfinite compositions, accessibility of the
category of arrows of a locally presentable category, or the covariant model structure on
simplicial sets itself.

Credit: @yhay81
-/

universe u v

namespace OMA.S_mo_324823

open CategoryTheory

/-- Elementary lifting property between morphisms `i : A ⟶ B` and `p : X ⟶ Y` in `𝒞`. -/
def HasLift {𝒞 : Type u} [Category.{v} 𝒞] {A B X Y : 𝒞} (i : A ⟶ B) (p : X ⟶ Y) : Prop :=
  ∀ (t : A ⟶ X) (b : B ⟶ Y), t ≫ p = i ≫ b → ∃ l : B ⟶ X, i ≫ l = t ∧ l ≫ p = b

/-- Left lifting class of a morphism property `S`. -/
def LLP {𝒞 : Type u} [Category.{v} 𝒞] (S : MorphismProperty 𝒞) : MorphismProperty 𝒞 :=
  fun _ _ i => ∀ ⦃X Y : 𝒞⦄ (p : X ⟶ Y), S p → HasLift i p

/-- Right lifting class of a morphism property `S`. -/
def RLP {𝒞 : Type u} [Category.{v} 𝒞] (S : MorphismProperty 𝒞) : MorphismProperty 𝒞 :=
  fun _ _ p => ∀ ⦃A B : 𝒞⦄ (i : A ⟶ B), S i → HasLift i p

/-- Lifting property for functions in `Type u`. -/
def HasLiftType {A B X Y : Type u} (i : A → B) (p : X → Y) : Prop :=
  ∀ (t : A → X) (b : B → Y), (∀ a, p (t a) = b (i a)) →
    ∃ l : B → X, (∀ a, l (i a) = t a) ∧ (∀ y, p (l y) = b y)

/-- Retract relation between morphisms `f : A ⟶ B` and `g : C ⟶ D`. -/
def IsRetractMor {𝒞 : Type u} [Category.{v} 𝒞] {A B C D : 𝒞}
    (f : A ⟶ B) (g : C ⟶ D) : Prop :=
  ∃ (sA : A ⟶ C) (rA : C ⟶ A) (sB : B ⟶ D) (rB : D ⟶ B),
    sA ≫ rA = 𝟙 A ∧ sB ≫ rB = 𝟙 B ∧ f ≫ sB = sA ≫ g ∧ g ≫ rB = rA ≫ f

/-- Galois connection and idempotence of `LLP`/`RLP`, saturation closure under isomorphisms,
composition, retracts, pushouts, and pullbacks, plus the `(Injective, Surjective)` weak
factorization orthogonality in `Type u`. -/
theorem main : (∀ (𝒞 : Type u) [Category.{v} 𝒞] (S T : MorphismProperty 𝒞), (S ≤ LLP T ↔ T ≤ RLP S) ∧ S ≤ LLP (RLP S) ∧ T ≤ RLP (LLP T) ∧ LLP (RLP (LLP S)) = LLP S ∧ RLP (LLP (RLP S)) = RLP S ∧ (∀ {A B : 𝒞} (f : A ⟶ B), IsIso f → LLP S f ∧ RLP S f) ∧ (∀ {A B C : 𝒞} (f : A ⟶ B) (g : B ⟶ C), LLP S f → LLP S g → LLP S (f ≫ g)) ∧ (∀ {A B C : 𝒞} (f : A ⟶ B) (g : B ⟶ C), RLP S f → RLP S g → RLP S (f ≫ g)) ∧ (∀ {A B C D : 𝒞} (f : A ⟶ B) (g : C ⟶ D), IsRetractMor f g → (LLP S g → LLP S f) ∧ (RLP S g → RLP S f)) ∧ (∀ {A B C D : 𝒞} (f : A ⟶ B) (t : A ⟶ C) (g : C ⟶ D) (b : B ⟶ D), IsPushout f t b g → LLP S f → LLP S g) ∧ (∀ {A B C D : 𝒞} (t : A ⟶ C) (f : A ⟶ B) (g : C ⟶ D) (b : B ⟶ D), IsPullback f t b g → RLP S g → RLP S f)) ∧ (∀ {A B : Type u} (f : A → B), Function.Injective f ↔ ∀ (X Y : Type u) (p : X → Y), Function.Surjective p → HasLiftType f p) ∧ (∀ {X Y : Type u} (p : X → Y), Function.Surjective p ↔ ∀ (A B : Type u) (f : A → B), Function.Injective f → HasLiftType f p) := by sorry

end OMA.S_mo_324823
