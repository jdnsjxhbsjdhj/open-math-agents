/-
Beck–Chevalley mate construction, uniqueness, and functoriality for squares of adjoints

Source: https://mathoverflow.net/questions/511769
Discussing the Beck–Chevalley comparison morphism β : v^* g_* ⟹ f_* u^*
associated to a commutative square of adjoints (f^* ⊣ f_*, g^* ⊣ g_*) and
lifting it to algebraic weak factorization systems (comments emphasize that
classically β is uniquely determined by the square of adjoints).

We formalize the exact categorical Beck–Chevalley mate calculus for ANY
categories A, B, C, D and adjunctions fL ⊣ fR (fL : C ⥤ A, fR : A ⥤ C) and
gL ⊣ gR (gL : D ⥤ B, gR : B ⥤ D) with functors u : B ⥤ A, v : D ⥤ C:
1. Canonical Beck–Chevalley mate uniqueness:
   For α : v ⋙ fL ⟶ gL ⋙ u and β : gR ⋙ v ⟶ u ⋙ fR,
   β = bcMate adjF adjG α iff for every X : B,
     fL.map (β.app X) ≫ adjF.counit.app (u.obj X) =
       α.app (gR.obj X) ≫ u.map (adjG.counit.app X)!
2. Identity law (reflexive square has trivial Beck–Chevalley comparison):
   bcMate adjF adjF (𝟙 (𝟭 C ⋙ fL)) = 𝟙 (fR ⋙ 𝟭 C)!
3. Equivalence with Adjunction.homEquiv:
   At every X : B, (bcMate adjF adjG α).app X equals
   adjF.homEquiv (v.obj (gR.obj X)) (u.obj X) (α.app (gR.obj X) ≫ u.map (adjG.counit.app X))!
4. Exact mate bijection when g is the identity adjunction (𝟭 B ⊣ 𝟭 B):
   For any adjunction fL ⊣ fR and functors u : B ⥤ A, v : B ⥤ C,
   bcMate induces a canonical bijection (v ⋙ fL ⟶ u) ≃ (v ⟶ u ⋙ fR)!

Not formalized: algebraic weak factorization systems or homotopy-coherent
∞-categorical spaces of Beck–Chevalley lifts.

Conventions: Explicit universes v, u; CategoryTheory with Adjunction and
functor composition ⋙ (diagrammatic order).
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_511769

universe v u

open CategoryTheory

/-- Canonical Beck–Chevalley mate β : gR ⋙ v ⟹ u ⋙ fR of α : v ⋙ fL ⟹ gL ⋙ u. -/
def bcMate {A B C D : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} D]
    {fL : C ⥤ A} {fR : A ⥤ C} (adjF : fL ⊣ fR)
    {gL : D ⥤ B} {gR : B ⥤ D} (adjG : gL ⊣ gR)
    {u : B ⥤ A} {v : D ⥤ C}
    (α : v ⋙ fL ⟶ gL ⋙ u) : gR ⋙ v ⟶ u ⋙ fR where
  app X :=
    adjF.unit.app (v.obj (gR.obj X)) ≫
      fR.map (α.app (gR.obj X) ≫ u.map (adjG.counit.app X))
  naturality X Y k := by
    dsimp only [Functor.comp_obj, Functor.comp_map]
    have hu := adjF.unit.naturality (v.map (gR.map k))
    dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hu
    rw [← Category.assoc, hu, Category.assoc, Category.assoc, ← fR.map_comp, ← fR.map_comp]
    congr 2
    have hnat := α.naturality (gR.map k)
    dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
    rw [← Category.assoc, hnat, Category.assoc, Category.assoc, ← u.map_comp, ← u.map_comp]
    congr 2
    exact adjG.counit.naturality k

theorem main : (∀ (A B C D : Type u) [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} D] (fL : C ⥤ A) (fR : A ⥤ C) (adjF : fL ⊣ fR) (gL : D ⥤ B) (gR : B ⥤ D) (adjG : gL ⊣ gR) (u : B ⥤ A) (v : D ⥤ C) (α : v ⋙ fL ⟶ gL ⋙ u) (β : gR ⋙ v ⟶ u ⋙ fR), β = bcMate adjF adjG α ↔ ∀ X : B, fL.map (β.app X) ≫ adjF.counit.app (u.obj X) = α.app (gR.obj X) ≫ u.map (adjG.counit.app X)) ∧ (∀ (A C : Type u) [Category.{v} A] [Category.{v} C] (fL : C ⥤ A) (fR : A ⥤ C) (adjF : fL ⊣ fR) (X : A), (bcMate adjF adjF (u := 𝟭 A) (v := 𝟭 C) (𝟙 (𝟭 C ⋙ fL))).app X = 𝟙 (fR.obj X)) ∧ (∀ (A B C D : Type u) [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} D] (fL : C ⥤ A) (fR : A ⥤ C) (adjF : fL ⊣ fR) (gL : D ⥤ B) (gR : B ⥤ D) (adjG : gL ⊣ gR) (u : B ⥤ A) (v : D ⥤ C) (α : v ⋙ fL ⟶ gL ⋙ u) (X : B), (bcMate adjF adjG α).app X = adjF.homEquiv (v.obj (gR.obj X)) (u.obj X) (α.app (gR.obj X) ≫ u.map (adjG.counit.app X))) ∧ (∀ (A B C : Type u) [Category.{v} A] [Category.{v} B] [Category.{v} C] (fL : C ⥤ A) (fR : A ⥤ C) (adjF : fL ⊣ fR) (u : B ⥤ A) (v : B ⥤ C), Function.Bijective (bcMate adjF (Adjunction.id (C := B)) (u := u) (v := v))) := by sorry

end OMA.S_mo_511769
