import Mathlib

/-!
# Limits over smooth affines and over all affines: when cofinality works, when it does not, and what replaces it

Source: https://mathoverflow.net/questions/308970

The post discusses the comparison of the limit over all affine schemes over X with the limit over the affine schemes which are
smooth over X, for QCoh of an Artin stack X (Gaitsgory-Rozenblyum, Proposition 1.4.2). Question 1: for X affine, is the
inclusion cofinal because the factorisation X' -> X = X is a final object of the comma category of each X' -> X? Question 2:
would this not work for all X? Question 3 asks how the induction (that is, descent) is used.

1. For X affine the argument is correct: the comma category of each X' -> X has the final object X' -> X = X. So it is
   contractible and the inclusion is final.
2. The argument needs X itself to be affine: the category of affine schemes over a scheme X has a final object if and only if
   X is affine.
3. What replaces it is descent. Let E be a category with a topology and P a class of objects of E such that (a) every object
   T is covered by objects which map to some S in P (existence of an atlas), and (b) two maps from T to objects of P factor
   locally on T through one object of P over both (the fibre product of two atlases has an atlas). Then for each sheaf the
   restriction of compatible families from E to P is bijective, so the two limits agree. This is the statement for sheaves
   of sets; E is the category of affine schemes over the stack X and P the smooth ones.
4. The hypotheses hold for every scheme X, already for the Zariski topology: for a Zariski sheaf F of sets on schemes over X the
   limit of F over all affine schemes over X and the limit over the smooth ones are both F(X), and the restriction
   between them is bijective.
-/

open CategoryTheory AlgebraicGeometry Limits Opposite

universe u v w w'

namespace OMA.S_mo_308970

/-- The restriction from compatible families of elements of a presheaf on E to compatible families on D. -/
def restrictSections {D : Type*} [Category* D] {E : Type*} [Category* E] (i : D ⥤ E) (F : Eᵒᵖ ⥤ Type w) :
    F.sections → (i.op ⋙ F).sections :=
  fun x => ⟨fun j => x.1 (i.op.obj j), fun f => x.2 (i.op.map f)⟩

/-- Evaluation of a compatible family at an object. -/
def evalSections {E : Type*} [Category* E] (F : Eᵒᵖ ⥤ Type w) (T : E) : F.sections → F.obj (op T) := fun x => x.1 (op T)

/-- The affine schemes over X. -/
def Aff (X : Scheme.{u}) : ObjectProperty (Over X) := fun S => IsAffine S.left

/-- The affine schemes which are smooth over X. -/
def SmAff (X : Scheme.{u}) : ObjectProperty (Over X) := fun S => IsAffine S.left ∧ Smooth S.hom

/-- The inclusion of the affine schemes which are smooth over X into the affine schemes over X. -/
abbrev incl (X : Scheme.{u}) : (SmAff X).FullSubcategory ⥤ (Aff X).FullSubcategory := 
  ObjectProperty.ιOfLE (P := SmAff X) (P' := Aff X) fun _ h => h.1

/-- Each object T is covered by objects which map to an object in P. -/
def HasAtlas {E : Type*} [Category* E] (J : GrothendieckTopology E) (P : ObjectProperty E) : Prop :=
  ∀ T : E, ∃ R ∈ J T, ∀ (T' : E) (f : T' ⟶ T), R f → ∃ S, P S ∧ Nonempty (T' ⟶ S)

/-- Two maps from T to objects in P factor, locally on T, through one object in P which maps to both. -/
def HasCommonRefinements {E : Type*} [Category* E] (J : GrothendieckTopology E) (P : ObjectProperty E) : Prop :=
  ∀ (T S₁ S₂ : E) (a₁ : T ⟶ S₁) (a₂ : T ⟶ S₂), P S₁ → P S₂ →
    ∃ R ∈ J T, ∀ (T' : E) (f : T' ⟶ T), R f →
      ∃ (S : E) (c : T' ⟶ S) (q₁ : S ⟶ S₁) (q₂ : S ⟶ S₂), P S ∧ f ≫ a₁ = c ≫ q₁ ∧ f ≫ a₂ = c ≫ q₂

theorem main :
    (∀ (X : Scheme.{u}) [IsAffine X],
      (∀ f : (Aff X).FullSubcategory, ∃ Z : StructuredArrow f (incl X), Nonempty (IsTerminal Z) ∧ IsIso Z.right.obj.hom) ∧
      (incl X).Final) ∧
    (∀ X : Scheme.{u}, (∃ T : (Aff X).FullSubcategory, Nonempty (IsTerminal T)) ↔ IsAffine X) ∧
    (∀ (E : Type v) [Category.{w'} E] (J : GrothendieckTopology E) (P : ObjectProperty E), HasAtlas J P →
      HasCommonRefinements J P → ∀ F : Eᵒᵖ ⥤ Type w, Presieve.IsSheaf J F →
        Function.Bijective (restrictSections P.ι F)) ∧
    (∀ (X : Scheme.{u}) (F : (Over X)ᵒᵖ ⥤ Type w), Presieve.IsSheaf (Scheme.zariskiTopology.over X) F →
      Function.Bijective (evalSections F (Over.mk (𝟙 X))) ∧
      Function.Bijective (restrictSections (Aff X).ι F) ∧ Function.Bijective (restrictSections (SmAff X).ι F) ∧
      Function.Bijective (restrictSections (incl X) ((Aff X).ι.op ⋙ F))) := by
  sorry

end OMA.S_mo_308970
