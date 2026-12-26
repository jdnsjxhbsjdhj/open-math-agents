import Mathlib

/-!
# Weighted Limits, Conical Limits, and Co/End Yoneda Reduction

Source: https://mathoverflow.net/questions/418421

MathOverflow question 418421 discusses weighted limits, ends, and coends as a
calculus establishing canonical isomorphisms via representables (referencing
Loregian's *Coend Calculus* and Kelly's *Basic Concepts of Enriched Category
Theory*).

This statement formalizes the exact `Set`/`Type`-weighted limit calculus in an
arbitrary category `C`:
1. **Weighted limit definition:** given a weight `W : J ⥤ Type w` and diagram
   `D : J ⥤ C`, a `W`-weighted limit `L` is an object with a natural isomorphism
   `Hom_C(X, L) ≃ (W ⟶ Hom_C(X, D -))` (i.e., `Nat(W, C(X, D -))`).
2. **Uniqueness up to unique isomorphism** of weighted limits.
3. **Conical limits as constant-weight limits:** for the constant terminal
   weight `W = const PUnit`, a `W`-weighted limit is equivalent to an ordinary
   (conical) limit cone of `D`.
4. **Yoneda weight reduction:** for the representable weight `W = Hom_J(j, -)`,
   `D.obj j` is canonically a `W`-weighted limit of `D` (establishing the exact
   weighted-limit analogue of the Yoneda isomorphism `∫_{k} [J(j, k), D(k)] ≅ D(j)`).
5. **Continuity of representables:** `Hom_C(A, -)` preserves weighted limits
   (the end `∫_j Hom_Type(W j, Hom_C(A, D j))` represents `Hom_C(A, lim^W D)`).
6. **End formula for natural transformations:** for `F, G : J ⥤ C`, the set of
   natural transformations `F ⟶ G` is bijective with the end (equalizer of the
   two action maps `∏_j Hom(F j, G j) ⇉ ∏_{u : j ⟶ k} Hom(F j, G k)`).

What is not stated: the speculative Gentzen-style deductive system / Lawvere
conjecture for general coend calculus.

Credit: @yhay81
-/

namespace OMA.S_mo_418421

open CategoryTheory

universe u v

/-- A `W`-weighted cone over `D : J ⥤ C` with vertex `X`. -/
structure WeightedCone {J : Type u} [Category.{v} J] {C : Type u} [Category.{v} C]
    (W : J ⥤ Type v) (D : J ⥤ C) (X : C) where
  leg : ∀ j : J, W.obj j → (X ⟶ D.obj j)
  naturality : ∀ {j k : J} (u : j ⟶ k) (w : W.obj j), leg k (W.map u w) = leg j w ≫ D.map u

/-- Precomposition of a weighted cone along `f : Y ⟶ X`. -/
def WeightedCone.precomp {J : Type u} [Category.{v} J] {C : Type u} [Category.{v} C]
    {W : J ⥤ Type v} {D : J ⥤ C} {X Y : C} (f : Y ⟶ X) (c : WeightedCone W D X) :
    WeightedCone W D Y where
  leg j w := f ≫ c.leg j w
  naturality u w := by rw [c.naturality u w, Category.assoc]

/-- Universal property: `(L, univ)` is a `W`-weighted limit of `D`. -/
def IsWeightedLimit {J : Type u} [Category.{v} J] {C : Type u} [Category.{v} C]
    (W : J ⥤ Type v) (D : J ⥤ C) (L : C) (univ : WeightedCone W D L) : Prop :=
  ∀ (X : C) (c : WeightedCone W D X), ∃! f : X ⟶ L, univ.precomp f = c

/-- Ordinary (conical) cone over `D : J ⥤ C` with vertex `X`. -/
structure RawCone {J : Type u} [Category.{v} J] {C : Type u} [Category.{v} C]
    (D : J ⥤ C) (X : C) where
  leg : ∀ j : J, X ⟶ D.obj j
  w : ∀ {j k : J} (u : j ⟶ k), leg j ≫ D.map u = leg k

/-- Universal property of a conical limit. -/
def IsConicalLimit {J : Type u} [Category.{v} J] {C : Type u} [Category.{v} C]
    (D : J ⥤ C) (L : C) (univ : RawCone D L) : Prop :=
  ∀ (X : C) (c : RawCone D X), ∃! f : X ⟶ L, ∀ j, f ≫ univ.leg j = c.leg j

/-- Constant terminal weight `j ↦ PUnit`. -/
def constUnitWeight (J : Type u) [Category.{v} J] : J ⥤ Type v where
  obj _ := PUnit.{v + 1}
  map _ := 𝟙 PUnit.{v + 1}
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Representable weight `j ↦ (j₀ ⟶ j)`. -/
def repWeight {J : Type u} [Category.{v} J] (j₀ : J) : J ⥤ Type v where
  obj j := j₀ ⟶ j
  map u := TypeCat.ofHom (fun f => f ≫ u)
  map_id _ := by ext f; exact Category.comp_id f
  map_comp u v := by ext f; exact (Category.assoc f u v).symm

/-- Canonical weighted cone with vertex `D.obj j₀` for weight `Hom_J(j₀, -)`. -/
def yonedaCone {J : Type u} [Category.{v} J] {C : Type u} [Category.{v} C]
    (D : J ⥤ C) (j₀ : J) : WeightedCone (repWeight j₀) D (D.obj j₀) where
  leg _ u := D.map (show j₀ ⟶ _ from u)
  naturality u w := D.map_comp w u

/-- The explicit end of the hom-bifunctor `Hom_C(F(-), G(-))`. -/
def HomEnd {J : Type u} [Category.{v} J] {C : Type u} [Category.{v} C]
    (F G : J ⥤ C) : Type (max u v) :=
  { α : ∀ j : J, F.obj j ⟶ G.obj j // ∀ {j k : J} (u : j ⟶ k), F.map u ≫ α k = α j ≫ G.map u }

theorem main : (∀ {J : Type u} [Category.{v} J] {C : Type u} [Category.{v} C] (W : J ⥤ Type v) (D : J ⥤ C) (L₁ L₂ : C) (c₁ : WeightedCone W D L₁) (c₂ : WeightedCone W D L₂), IsWeightedLimit W D L₁ c₁ → IsWeightedLimit W D L₂ c₂ → ∃! e : L₁ ≅ L₂, c₂.precomp e.hom = c₁) ∧ (∀ {J : Type u} [Category.{v} J] {C : Type u} [Category.{v} C] (D : J ⥤ C) (L : C) (c : WeightedCone (constUnitWeight J) D L), IsWeightedLimit (constUnitWeight J) D L c ↔ IsConicalLimit D L ⟨fun j => c.leg j (show (constUnitWeight J).obj j from PUnit.unit), fun u => (c.naturality u (show (constUnitWeight J).obj _ from PUnit.unit)).symm⟩) ∧ (∀ {J : Type u} [Category.{v} J] {C : Type u} [Category.{v} C] (D : J ⥤ C) (j₀ : J), IsWeightedLimit (repWeight j₀) D (D.obj j₀) (yonedaCone D j₀)) ∧ (∀ {J : Type u} [Category.{v} J] {C : Type u} [Category.{v} C] (W : J ⥤ Type v) (D : J ⥤ C) (L : C) (c : WeightedCone W D L), IsWeightedLimit W D L c → ∀ A : C, Nonempty ((A ⟶ L) ≃ WeightedCone W D A)) ∧ (∀ {J : Type u} [Category.{v} J] {C : Type u} [Category.{v} C] (F G : J ⥤ C), Nonempty ((F ⟶ G) ≃ HomEnd F G)) := by sorry

end OMA.S_mo_418421
