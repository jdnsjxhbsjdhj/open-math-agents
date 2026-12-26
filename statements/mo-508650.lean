import Mathlib

/-!
# Two-dimensional sites are not covered by categories with trivial 2-cells

Source: https://mathoverflow.net/questions/508650
Credit: @Kay0k1

The post compares candidate internal languages for (infinity, 2)-topoi.  Its starting point is the claim
that simplicial type theory has models built from sites that are (infinity, 1)-categories, where the
synthetic categories are the category objects of a topos of space-valued sheaves, but is not the internal
language of (infinity, 2)-topoi on general (infinity, 2)-sites.  This file proves the obstruction behind
that claim one level down, for (2,2)-categories of presheaves of small categories: pseudofunctors, strong
transformations and modifications, as in Mathlib.

An object D is discrete if all categories Hom(X, D) are equivalent to sets.  The discrete objects detect
2-cells if two parallel 2-cells from X to Y agree as soon as they agree after restriction along every
map D -> X with D discrete.

1. On a one-dimensional site, a category C, the discrete objects detect 2-cells.  This is the
   principle that a synthetic category is controlled by its underlying space of objects.
2. On the 2-site with one object, one 1-cell and the monoid (N, +) of 2-cells, they do not.
3. The property is invariant under biequivalence, so the presheaf 2-category of this 2-site is not
   biequivalent to the presheaf 2-category of any small category C.

So a type theory in which the discrete types detect 2-cells is not sound for all 2-topoi.
-/

namespace OMA.S_mo_508650

open CategoryTheory Bicategory Pseudofunctor.StrongTrans

universe w v u w' v' u'

/-- D is discrete: each category Hom(X, D) is a groupoid with at most one arrow between two objects. -/
def IsDiscreteObj {K : Type u} [Bicategory.{w, v} K] (D : K) : Prop :=
  ∀ (X : K) (f g : X ⟶ D), Subsingleton (f ⟶ g) ∧ ∀ a : f ⟶ g, IsIso a

/-- Restriction to discrete objects detects equality of 2-cells. -/
def DiscreteDetects (K : Type u) [Bicategory.{w, v} K] : Prop :=
  ∀ (X Y : K) (f g : X ⟶ Y) (a b : f ⟶ g),
    (∀ (D : K) (h : D ⟶ X), IsDiscreteObj D → h ◁ a = h ◁ b) → a = b

/-- A biequivalence: an equivalence on all Hom categories, and surjective on objects up to
equivalence. -/
def IsBiequivalence {K : Type u} [Bicategory.{w, v} K] {K' : Type u'} [Bicategory.{w', v'} K']
    (P : Pseudofunctor K K') : Prop :=
  (∀ X Y : K, (P.mapFunctor X Y).IsEquivalence) ∧ ∀ Z : K', ∃ X : K, Nonempty (P.obj X ≌ Z)

/-- The 2-site with one object, one 1-cell, and the natural numbers under addition as 2-cells. -/
inductive Pt : Type
  | pt : Pt

/-- The only 1-cell. -/
inductive Pt.Cell : Type
  | one : Pt.Cell

instance : Category Pt.Cell where
  Hom _ _ := ℕ
  id _ := (0 : ℕ)
  comp a b := (a + b : ℕ)
  id_comp a := Nat.zero_add a
  comp_id a := Nat.add_zero a
  assoc a b c := Nat.add_assoc a b c

/-- The unique isomorphism given by the 2-cell 0. -/
def Pt.zeroIso (f g : Pt.Cell) : f ≅ g where
  hom := (0 : ℕ)
  inv := (0 : ℕ)

instance : Bicategory Pt where
  Hom _ _ := Pt.Cell
  id _ := .one
  comp _ _ := .one
  whiskerLeft _ _ _ a := (a : ℕ)
  whiskerRight a _ := (a : ℕ)
  associator _ _ _ := Pt.zeroIso _ _
  leftUnitor _ := Pt.zeroIso _ _
  rightUnitor _ := Pt.zeroIso _ _
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft a := ((Nat.zero_add _).trans (Nat.add_zero a)).symm
  comp_whiskerLeft _ _ _ _ a := ((Nat.zero_add _).trans (Nat.add_zero a)).symm
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id a := ((Nat.zero_add _).trans (Nat.add_zero a)).symm
  whiskerRight_comp a _ _ := ((Nat.zero_add _).trans (Nat.add_zero a)).symm
  whisker_assoc _ _ _ a _ := ((Nat.zero_add _).trans (Nat.add_zero a)).symm
  whisker_exchange a b := Nat.add_comm b a
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- Presheaves of small categories on a bicategory. -/
abbrev Psh (B : Type) [Bicategory.{0, 0} B] := Pseudofunctor Bᵒᵖ Cat.{0, 0}

theorem main :
    -- (1) one-dimensional sites
    (∀ (C : Type) [Category.{0} C], DiscreteDetects (Psh (LocallyDiscrete C))) ∧
    -- (2) the two-dimensional site
    ¬ DiscreteDetects (Psh Pt) ∧
    -- (3) invariance, and the conclusion
    (∀ (K : Type u) [Bicategory.{w, v} K] (K' : Type u') [Bicategory.{w', v'} K']
      (P : Pseudofunctor K K'), IsBiequivalence P → DiscreteDetects K' → DiscreteDetects K) ∧
    ∀ (C : Type) [Category.{0} C], ¬ ∃ P : Pseudofunctor (Psh Pt) (Psh (LocallyDiscrete C)),
      IsBiequivalence P := by
  sorry

end OMA.S_mo_508650
