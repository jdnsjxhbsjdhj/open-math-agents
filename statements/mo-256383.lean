/-
Simple fibration over a category with binary products: category structure, cartesian lifts, and fiber over 1

Source: https://mathoverflow.net/questions/256383
Asking about a "fundamental construction" from Bart Jacobs's thesis/book on
fibrations; comments identify it as the "fiberwise simple fibration", built
from the simple fibration Simp(C) whose objects are pairs (I, X) and whose
morphisms (I, X) → (J, Y) are pairs (u : I → J, f : I × X → Y).

We formalize the exact categorical structure of Jacobs's simple fibration
Simp(C) for ANY category C with binary products and a terminal object:
1. Genuine Category structure on SimpleFib C:
   - objects: pairs (I, X) : C × C;
   - morphisms (I, X) → (J, Y): pairs (u : I ⟶ J, f : I ⨯ X ⟶ Y);
   - identity: (𝟙 I, prod.snd);
   - composition: (u, f) ≫ (v, g) = (u ≫ v, prod.lift (prod.fst ≫ u) f ≫ g);
   all three category laws (id_comp, comp_id, assoc) hold!
2. Projection functor proj : SimpleFib C ⥤ C sending (I, X) ↦ I and (u, f) ↦ u!
3. Exact cartesian lifts (the Grothendieck fibration axiom!):
   For EVERY morphism u : I ⟶ J in C and EVERY object (J, Y) over J, the
   weakening/reindexing morphism cartLift u Y = (u, prod.snd) : (I, Y) ⟶ (J, Y)
   lies over u and satisfies the exact universal property of a cartesian
   morphism: for ANY (K, Z), ANY g : (K, Z) ⟶ (J, Y), and ANY w : K ⟶ I with
   w ≫ u = g.u, there exists a UNIQUE lift h : (K, Z) ⟶ (I, Y) with
   h.u = w and h ≫ cartLift u Y = g!
4. Fiber over the terminal object ⊤_ C is equivalent (isomorphic) to C:
   (⊤_ C, X) ↦ X gives a fully faithful bijection Hom((⊤_ C, X), (⊤_ C, Y)) ≃ (X ⟶ Y)!

Not formalized: extending the simple fibration fiberwise to an arbitrary
cloven Grothendieck fibration E → B.

Conventions: Explicit universes v, u; CategoryTheory with HasBinaryProducts
and HasTerminal.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_256383

universe v u

open CategoryTheory CategoryTheory.Limits

/-- Objects of Bart Jacobs's simple fibration Simp(C). -/
structure SimpleFib (C : Type u) where
  base : C
  fiber : C

/-- Morphisms (I, X) → (J, Y) in Simp(C): pairs (u : I ⟶ J, f : I ⨯ X ⟶ Y). -/
structure SimpleHom {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    (A B : SimpleFib C) where
  u : A.base ⟶ B.base
  f : A.base ⨯ A.fiber ⟶ B.fiber

noncomputable instance {C : Type u} [Category.{v} C] [HasBinaryProducts C] :
    Category.{v} (SimpleFib C) where
  Hom A B := SimpleHom A B
  id A := ⟨𝟙 A.base, prod.snd⟩
  comp α β := ⟨α.u ≫ β.u, prod.lift (prod.fst ≫ α.u) α.f ≫ β.f⟩
  id_comp α := by
    rename_i A B
    cases α with
    | mk u f =>
      simp only [Category.id_comp]
      congr 1
      have hlift : prod.lift (prod.fst ≫ 𝟙 A.base) prod.snd = 𝟙 (A.base ⨯ A.fiber) := by
        apply prod.hom_ext <;> simp
      rw [hlift, Category.id_comp]
  comp_id α := by
    cases α with
    | mk u f =>
      simp only [Category.comp_id]
      congr 1
      exact prod.lift_snd _ _
  assoc α β γ := by
    rename_i W X Y Z
    cases α with
    | mk u f =>
      cases β with
      | mk v g =>
        cases γ with
        | mk w h =>
          simp only [Category.assoc]
          congr 1
          conv_rhs => rw [← Category.assoc]
          refine congrArg (· ≫ h) (prod.hom_ext ?_ ?_)
          · simp only [prod.lift_fst, Category.assoc, prod.lift_fst_assoc]
          · rw [prod.lift_snd, Category.assoc]
            exact congrArg (prod.lift (prod.fst ≫ u) f ≫ ·)
              (prod.lift_snd (prod.fst ≫ v) g).symm

/-- Projection functor Simp(C) ⥤ C. -/
def projFunctor (C : Type u) [Category.{v} C] [HasBinaryProducts C] : SimpleFib C ⥤ C where
  obj A := A.base
  map α := α.u
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Canonical cartesian lift (u, prod.snd) : (I, Y) ⟶ (J, Y) over u : I ⟶ J. -/
noncomputable def cartLift {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    {I J : C} (u : I ⟶ J) (Y : C) :
    (⟨I, Y⟩ : SimpleFib C) ⟶ ⟨J, Y⟩ :=
  ⟨u, prod.snd⟩

theorem main : (∀ (C : Type u) [Category.{v} C] [HasBinaryProducts C] {I J K : C} (u : I ⟶ J) (Y Z : C) (g : (⟨K, Z⟩ : SimpleFib C) ⟶ ⟨J, Y⟩) (w : K ⟶ I), w ≫ u = g.u → ∃! h : (⟨K, Z⟩ : SimpleFib C) ⟶ ⟨I, Y⟩, h.u = w ∧ h ≫ cartLift u Y = g) ∧ (∀ (C : Type u) [Category.{v} C] [HasBinaryProducts C] (A B : SimpleFib C) (α : A ⟶ B), (projFunctor C).map α = α.u) ∧ (∀ (C : Type u) [Category.{v} C] [HasBinaryProducts C] [HasTerminal C] (X Y : C), Nonempty (((⟨⊤_ C, X⟩ : SimpleFib C) ⟶ ⟨⊤_ C, Y⟩) ≃ (X ⟶ Y))) := by sorry

end OMA.S_mo_256383
