import Mathlib

/-!
# Fibred categories versus pseudofunctors as models for stacks

Source: https://mathoverflow.net/questions/339537

The post compares two descriptions of a stack in groupoids over C: a category D with a functor D -> C satisfying some conditions, or a functor from the opposite
of C to groupoids, in the weak sense, satisfying some conditions; and asks for situations where one is easier than the other. The theorem
makes the comparison precise for the underlying structures (before the descent condition, which is not discussed here).

1. The Grothendieck construction of a pseudofunctor with values in groupoids is a category fibred in groupoids.

2. Every fibred category p : D -> C is equivalent, in the bicategory of categories over C, to the Grothendieck construction of a pseudofunctor F; the values
of F are groupoids if p is fibred in groupoids. So the two descriptions carry the same information.

3. A concrete difference: for a group homomorphism G -> H, the functor of one-object categories BG -> BH is fibred in groupoids if and only if G -> H is
surjective, but pullbacks can be chosen in a strictly functorial way (a splitting) if and only if the group extension splits.
For example there is no strictly functorial choice for the extension of Z/2 by Z/2 with total group Z/4. The fibred category sees every group extension without any
choice, while a description by a functor needs the coherence data of a pseudofunctor.
-/

open CategoryTheory Functor Opposite Bicategory

namespace OMA.S_mo_339537

universe v u

/-- p : D -> C is fibred in groupoids: it is a fibred category and all its fibres are groupoids. -/
def FiberedInGroupoids {D : Type*} {C : Type*} [Category* D] [Category* C] (p : D ⥤ C) : Prop :=
  p.IsFibered ∧ ∀ S : C, IsGroupoid (Fiber p S)

/-- p has a splitting: a choice of a pullback o f a -> a, for all f : R -> S and a over S, which is strictly compatible with identities and composition. -/
def HasSplitting {D : Type*} {C : Type*} [Category* D] [Category* C] (p : D ⥤ C) : Prop :=
  ∃ (o : ∀ {R S : C} (_ : R ⟶ S) (_ : Fiber p S), Fiber p R) (l : ∀ {R S : C} (f : R ⟶ S) (a : Fiber p S), (o f a).1 ⟶ a.1),
    (∀ {R S : C} (f : R ⟶ S) (a : Fiber p S), p.IsCartesian f (l f a)) ∧
    (∀ {S : C} (a : Fiber p S), ∃ h : o (𝟙 S) a = a, l (𝟙 S) a = eqToHom (congrArg Subtype.val h)) ∧
    (∀ {R S T : C} (g : R ⟶ S) (f : S ⟶ T) (a : Fiber p T), ∃ h : o (g ≫ f) a = o g (o f a),
      l (g ≫ f) a = eqToHom (congrArg Subtype.val h) ≫ l g (o f a) ≫ l f a)

theorem main :
    (∀ (C : Type u) [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, u}),
      (∀ S : C, IsGroupoid (F.obj ⟨op S⟩)) → FiberedInGroupoids (Pseudofunctor.CoGrothendieck.forget F)) ∧
    (∀ (C : Type u) [Category.{v} C] (D : Type u) [Category.{v} D] (p : D ⥤ C), p.IsFibered →
      ∃ F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, u},
        Nonempty (Bicategory.Equivalence (BasedCategory.ofFunctor p) (BasedCategory.ofFunctor (Pseudofunctor.CoGrothendieck.forget F))) ∧
        (FiberedInGroupoids p → ∀ S : C, IsGroupoid (F.obj ⟨op S⟩))) ∧
    (∀ (G H : Type u) [Group G] [Group H] (φ : G →* H),
      (FiberedInGroupoids φ.toFunctor ↔ Function.Surjective φ) ∧
      (HasSplitting φ.toFunctor ↔ ∃ s : H →* G, φ.comp s = MonoidHom.id H)) ∧
    (∃ φ : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2), FiberedInGroupoids φ.toFunctor ∧ ¬ HasSplitting φ.toFunctor) := by
  sorry

end OMA.S_mo_339537
