import Mathlib

/-!
# Which notions extend from schemes or manifolds to stacks: exactly the ones which are local for the covers

Source: https://mathoverflow.net/questions/336912
Credit: @Kay0k1

The post asks which notions of the geometry of schemes and manifolds are extended to algebraic and differentiable stacks.  main proves
the embedding of objects in stacks, a criterion for properties of objects, and a formula for functions and other sheaves of sets.

Conventions.  C is a category of geometric objects, such as schemes or manifolds, and cov is a class of morphisms, the covers, such as
smooth surjective morphisms or surjective submersions.  A stack is given by a category X fibred in groupoids with projection p from X
to C.  The descent condition for stacks is not needed, so main holds for all categories fibred in groupoids.  An object t of X over T
is the same as a morphism from T to the stack (Yoneda).  The product of t and x in the category X is the fibre product of T and U over
the stack.  So an object x over U is an atlas if for each t the product of t and x exists and its projection to t lies over a cover.

1. The post states without proof that objects of C embed in stacks.  The stack of T is the category Over T of morphisms to T.
   A functor F from Over T to Over T' which commutes with the projections to C, up to an isomorphism α, comes from a unique
   morphism from T to T', so nothing is lost when an object is replaced by its stack.

A property Q of objects of C extends to stacks if one can define that a stack has Q if some atlas U has Q, that is, if this does not
depend on the atlas.
2. Q extends to stacks if and only if Q is local for covers: for each cover from W to T, Q(W) holds if and only if Q(T) holds.
3. Let A be a presheaf of sets on C which satisfies the sheaf condition for covers, and x an atlas over U.  A section of A over the
   stack is a compatible family of elements of A(p t) for all t.  Restriction to the atlas is a bijection from the sections over the
   stack to the elements of A(U) whose two pullbacks to U ×_X U agree.
-/

namespace OMA.S_mo_336912

open CategoryTheory Limits Opposite

/-- The functor p makes X a category fibred in groupoids: objects can be restricted, and each morphism of X is cartesian. -/
structure IsFibredInGroupoids {C X : Type 1} [Category.{0} C] [Category.{0} X] (p : X ⥤ C) : Prop where
  lift : ∀ (x : X) (T : C) (f : T ⟶ p.obj x), ∃ (y : X) (g : y ⟶ x) (e : p.obj y ≅ T), p.map g = e.hom ≫ f
  cartesian : ∀ (x y z : X) (g : y ⟶ x) (h : z ⟶ x) (k : p.obj z ⟶ p.obj y), k ≫ p.map g = p.map h →
    ∃! l : z ⟶ y, p.map l = k ∧ l ≫ g = h

/-- The object w with the morphisms a and b is the product of t and x. -/
def IsProduct {X : Type 1} [Category.{0} X] {w t x : X} (a : w ⟶ t) (b : w ⟶ x) : Prop :=
  ∀ (z : X) (f : z ⟶ t) (g : z ⟶ x), ∃! l : z ⟶ w, l ≫ a = f ∧ l ≫ b = g

/-- The object x is an atlas of the stack X: all fibre products with x exist and give covers. -/
def IsAtlas {C X : Type 1} [Category.{0} C] [Category.{0} X] (p : X ⥤ C) (cov : MorphismProperty C) (x : X) : Prop :=
  ∀ t : X, ∃ (w : X) (a : w ⟶ t) (b : w ⟶ x), IsProduct a b ∧ cov (p.map a)

/-- The property Q extends to stacks: it does not depend on the choice of an atlas. -/
def ExtendsToStacks {C : Type 1} [Category.{0} C] (cov : MorphismProperty C) (Q : C → Prop) : Prop :=
  ∀ (X : Type 1) [Category.{0} X] (p : X ⥤ C), IsFibredInGroupoids p →
    ∀ x y : X, IsAtlas p cov x → IsAtlas p cov y → (Q (p.obj x) ↔ Q (p.obj y))

/-- The property Q is local for covers. -/
def IsLocal {C : Type 1} [Category.{0} C] (cov : MorphismProperty C) (Q : C → Prop) : Prop :=
  ∀ (W T : C) (f : W ⟶ T), cov f → (Q W ↔ Q T)

/-- The sheaf condition of A for all covers. -/
def SheafForCovers {C : Type 1} [Category.{0} C] (cov : MorphismProperty C) (A : Cᵒᵖ ⥤ Type) : Prop :=
  ∀ (W T : C) (f : W ⟶ T), cov f → ∀ a : A.obj (op W),
    (∀ (Z : C) (g h : Z ⟶ W), g ≫ f = h ≫ f → A.map g.op a = A.map h.op a) → ∃! b : A.obj (op T), A.map f.op b = a

/-- A section of A over the stack X: a compatible family of elements. -/
def IsSection {C X : Type 1} [Category.{0} C] [Category.{0} X] (p : X ⥤ C) (A : Cᵒᵖ ⥤ Type)
    (s : ∀ t : X, A.obj (op (p.obj t))) : Prop :=
  ∀ (t t' : X) (f : t ⟶ t'), A.map (p.map f).op (s t') = s t

theorem main :
    ∀ (C : Type 1) [Category.{0} C] [HasPullbacks C] (cov : MorphismProperty C),
      cov.IsStableUnderBaseChange → (∀ (U V : C) (f : U ⟶ V), IsIso f → cov f) →
      (∀ (T T' : C) (F : Over T ⥤ Over T') (α : F ⋙ Over.forget T' ≅ Over.forget T),
        ∃! f : T ⟶ T', ∃ β : F ≅ Over.map f, ∀ t, (β.hom.app t).left = α.hom.app t) ∧
      (∀ Q : C → Prop, ExtendsToStacks cov Q ↔ IsLocal cov Q) ∧
      (∀ A : Cᵒᵖ ⥤ Type, SheafForCovers cov A →
        ∀ (X : Type 1) [Category.{0} X] (p : X ⥤ C), IsFibredInGroupoids p → ∀ x : X, IsAtlas p cov x →
          ∀ (w : X) (q₁ q₂ : w ⟶ x), IsProduct q₁ q₂ → ∀ a : A.obj (op (p.obj x)),
            (A.map (p.map q₁).op a = A.map (p.map q₂).op a → ∃! s, IsSection p A s ∧ s x = a) ∧
            ((∃ s, IsSection p A s ∧ s x = a) → A.map (p.map q₁).op a = A.map (p.map q₂).op a)) := by
  sorry

end OMA.S_mo_336912
