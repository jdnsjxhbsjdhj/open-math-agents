import Mathlib

/-!
# What the existence of a moduli stack says about a moduli problem

Source: https://mathoverflow.net/questions/47349

The post considers a moduli problem in two forms: the functor which sends `S` to the set of families over `S`, and the
assignment which sends `S` to the groupoid of families over `S`. It says that nontrivial automorphisms are responsible for the
failure of the first form to be a space, and asks what the failure of the second form to be a stack indicates, and what the
existence of a moduli stack implies.

A moduli problem is here a pseudofunctor `F` from `Cᵒᵖ` to categories in which all morphisms are isomorphisms, and stacks are
those of Mathlib, for any Grothendieck topology `J` on `C`. `isoClasses F` is the naive moduli functor of isomorphism classes.
For a covering sieve `R` of `S` a descent datum is a family of objects over the members of `R` with compatible gluing
isomorphisms.

`main` states:
1. If `F` is a stack, each descent datum `D` which is locally isomorphic to a family `M` over `S` comes from a family `N` over
   `S`. The naive functor does not distinguish `N` and `M` on the members of `R`, and `N` is isomorphic to `M` if and only if
   `D` is isomorphic to the trivial descent datum of `M`.
2. So for a stack `F` the naive functor is separated for `R` if and only if there are no such twisted forms.
3. If no family has a nontrivial automorphism, then `F` is a stack if and only if the naive moduli functor is a sheaf of sets.
   So without automorphisms the failure to be a stack means that families, or their isomorphisms, are not determined locally,
   and passing to stacks gives nothing new.
-/

namespace OMA.S_mo_47349

open CategoryTheory Opposite Bicategory

universe v u v' u'

variable {C : Type u} [Category.{v} C]

/-- The naive moduli functor: isomorphism classes of families. -/
def isoClasses (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) : Cᵒᵖ ⥤ Type u' where
  obj S := Quotient (isIsomorphicSetoid (F.obj (.mk S)))
  map f := ↾(Quotient.map (F.map f.toLoc).toFunctor.obj
    (fun _ _ h => h.elim fun e => ⟨(F.map f.toLoc).toFunctor.mapIso e⟩))
  map_id S := by
    ext x
    induction x using Quotient.inductionOn with
    | h M => exact Quotient.sound ⟨(Cat.Hom.toNatIso (F.mapId (.mk S))).app M⟩
  map_comp f g := by
    ext x
    induction x using Quotient.inductionOn with
    | h M => exact Quotient.sound ⟨(Cat.Hom.toNatIso (F.mapComp f.toLoc g.toLoc)).app M⟩

/-- The isomorphism class of a family. -/
def cls (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) {S : C} (M : F.obj (.mk (op S))) : (isoClasses F).obj (op S) :=
  Quotient.mk (isIsomorphicSetoid (F.obj (.mk (op S)))) M

/-- Descent data for a sieve. -/
abbrev Desc (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) {S : C} (R : Sieve S) :=
  F.DescentData (fun f : R.arrows.category => f.obj.hom)

/-- The descent datum of a family over `S`. -/
abbrev triv (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) {S : C} (R : Sieve S) (M : F.obj (.mk (op S))) : Desc F R :=
  (F.toDescentData (fun f : R.arrows.category => f.obj.hom)).obj M

/-- `D` is locally isomorphic to `M`, without a compatibility of the isomorphisms. -/
def LocIso {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {S : C} {R : Sieve S} (D : Desc F R) (M : F.obj (.mk (op S))) : Prop :=
  ∀ i, Nonempty (D.obj i ≅ (triv F R M).obj i)

theorem main : ∀ (C : Type u) [Category.{v} C] (J : GrothendieckTopology C) (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}),
    (∀ S (M N : F.obj S) (φ : M ⟶ N), IsIso φ) →
    -- a stack contains the twisted forms, which the naive functor does not see locally
    (F.IsStack J → ∀ (S : C) (R : Sieve S), R ∈ J S → ∀ (M : F.obj (.mk (op S))) (D : Desc F R), LocIso D M →
      ∃ N : F.obj (.mk (op S)), Nonempty (triv F R N ≅ D) ∧
        (∀ (Y : C) (f : Y ⟶ S), R f → (isoClasses F).map f.op (cls F N) = (isoClasses F).map f.op (cls F M)) ∧
        (cls F N = cls F M ↔ Nonempty (D ≅ triv F R M))) ∧
    -- the naive functor of a stack is separated if and only if there are no twisted forms
    (F.IsStack J → ∀ (S : C) (R : Sieve S), R ∈ J S → (Presieve.IsSeparatedFor (isoClasses F) R.arrows ↔
      ∀ (M : F.obj (.mk (op S))) (D : Desc F R), LocIso D M → Nonempty (D ≅ triv F R M))) ∧
    -- without automorphisms, stacks are the same as sheaves of sets
    ((∀ S (M : F.obj S) (φ : M ⟶ M), φ = 𝟙 M) → (F.IsStack J ↔ Presieve.IsSheaf J (isoClasses F))) := by
  sorry

end OMA.S_mo_47349
