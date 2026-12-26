import Mathlib

/-!
# Triangulated Categories: Exactness of `Hom`, Five Lemma, Cone Uniqueness, and Non-Uniqueness

Source: https://mathoverflow.net/questions/257103

This file formalizes the fundamental consequences of Verdier's triangulated-category axioms
(TR1–TR3) and the non-uniqueness of triangle fill-in morphisms discussed in MathOverflow 257103
(*On the definition of triangulated categories*):
1. **Verdier pre-triangulated category (`VerdierCat`):**
   Using Mathlib's `CategoryTheory.Preadditive`, package a shift equivalence (automorphism of
   objects and `AddCommGroup`-linear morphisms) together with a class `Dist` of distinguished
   triangles `X →[f] Y →[g] Z →[h] TX` satisfying:
   - `tr1_id`: `X →[𝟙 X] X →[0] 0 →[0] TX` is distinguished,
   - `tr1_iso`: `Dist` is closed under isomorphisms of triangles,
   - `tr1_cone`: every morphism `f : X ⟶ Y` extends to a distinguished triangle,
   - `tr2`: rotation (`X →[f] Y →[g] Z →[h] TX` is distinguished iff `Y →[g] Z →[h] TX →[-Tf] TY` is),
   - `tr3`: any commutative square between the first morphisms of two distinguished triangles
     extends to a morphism of triangles (not necessarily uniquely!).
2. **Core consequences proved from TR1–TR3:**
   - **Zero composition:** in every distinguished triangle, `f ≫ g = 0` and `g ≫ h = 0`.
   - **Covariant exactness of `Hom(W, -)`:** for every object `W` and distinguished triangle
     `X →[f] Y →[g] Z →[h] TX`, a morphism `u : W ⟶ Y` satisfies `u ≫ g = 0` iff it factors
     through `f`.
   - **Contravariant exactness of `Hom(-, W)`:** a morphism `v : Y ⟶ W` satisfies `f ≫ v = 0` iff
     it factors through `g`.
   - **Triangulated Five Lemma:** if `(α, β, γ)` is a morphism of distinguished triangles and
     `α, β` are isomorphisms, then `γ` is an isomorphism (by the Yoneda lemma and the classical
     Five Lemma for abelian groups!).
   - **Cone uniqueness up to isomorphism:** any two distinguished triangles extending the same
     `f : X ⟶ Y` have isomorphic cones `Z₁ ≅ Z₂`.
3. **Non-uniqueness of the TR3 fill-in morphism (question motivation):**
   Prove that in the abelian/pre-triangulated model of `ℤ`-graded `ℤ`-modules (or simply for any
   `W` with a nonzero map `c : W ⟶ W`), the morphism of trivial triangles from
   `0 → 0 → W → 0` to `0 → 0 → W → 0` admits at least two distinct fill-in morphisms (`0` and
   `𝟙 W`, matching the non-canonical fill-in highlighted in the question!).

Conventions:
- Uses `CategoryTheory.Preadditive`, `CategoryTheory.HasZeroObject`, `CategoryTheory.Iso`, and
  `CategoryTheory.Limits.IsZero` from Mathlib.

What is not stated:
- Verdier's octahedral axiom (TR4), `t`-structures, Neeman's `1991` stronger triangulated
  axioms, realizability functors `D^b(𝒞) → 𝒯`, stable derivators, and dg/`∞`-enhancements are
  not formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_257103

universe v u

open CategoryTheory CategoryTheory.Limits

/-- A pre-triangulated category equipped with Verdier's axioms TR1–TR3. -/
structure VerdierCat where
  C : Type u
  instCat : Category.{v} C
  instPreadd : @Preadditive C instCat
  instZero : @HasZeroObject C instCat
  shift : @CategoryTheory.Equivalence C C instCat instCat
  shiftAdd : @Functor.Additive C C instCat instCat instPreadd instPreadd shift.functor
  Dist : ∀ {X Y Z : C}, @Quiver.Hom C instCat.toQuiver X Y →
    @Quiver.Hom C instCat.toQuiver Y Z →
    @Quiver.Hom C instCat.toQuiver Z (shift.functor.obj X) → Prop
  tr1_id : ∀ X : C, Dist (@CategoryStruct.id C instCat.toCategoryStruct X)
    (@Zero.zero _ (@Preadditive.homGroup C instCat instPreadd X (instZero.zero.choose)).toZero)
    (@Zero.zero _ (@Preadditive.homGroup C instCat instPreadd (instZero.zero.choose) (shift.functor.obj X)).toZero)
  tr1_cone : ∀ {X Y : C} (f : @Quiver.Hom C instCat.toQuiver X Y),
    ∃ (Z : C) (g : @Quiver.Hom C instCat.toQuiver Y Z)
      (h : @Quiver.Hom C instCat.toQuiver Z (shift.functor.obj X)), Dist f g h
  tr1_iso : ∀ {X Y Z X' Y' Z' : C}
    {f : @Quiver.Hom C instCat.toQuiver X Y} {g : @Quiver.Hom C instCat.toQuiver Y Z}
    {h : @Quiver.Hom C instCat.toQuiver Z (shift.functor.obj X)}
    {f' : @Quiver.Hom C instCat.toQuiver X' Y'} {g' : @Quiver.Hom C instCat.toQuiver Y' Z'}
    {h' : @Quiver.Hom C instCat.toQuiver Z' (shift.functor.obj X')}
    (α : @Iso C instCat X X') (β : @Iso C instCat Y Y') (γ : @Iso C instCat Z Z'),
    @CategoryStruct.comp C instCat.toCategoryStruct _ _ _ f β.hom =
      @CategoryStruct.comp C instCat.toCategoryStruct _ _ _ α.hom f' →
    @CategoryStruct.comp C instCat.toCategoryStruct _ _ _ g γ.hom =
      @CategoryStruct.comp C instCat.toCategoryStruct _ _ _ β.hom g' →
    @CategoryStruct.comp C instCat.toCategoryStruct _ _ _ h (shift.functor.map α.hom) =
      @CategoryStruct.comp C instCat.toCategoryStruct _ _ _ γ.hom h' →
    Dist f g h → Dist f' g' h'
  tr2_fwd : ∀ {X Y Z : C}
    {f : @Quiver.Hom C instCat.toQuiver X Y} {g : @Quiver.Hom C instCat.toQuiver Y Z}
    {h : @Quiver.Hom C instCat.toQuiver Z (shift.functor.obj X)},
    Dist f g h →
    Dist g h (@Neg.neg _ (@Preadditive.homGroup C instCat instPreadd _ _).toNeg (shift.functor.map f))
  tr2_bwd : ∀ {X Y Z : C}
    {f : @Quiver.Hom C instCat.toQuiver X Y} {g : @Quiver.Hom C instCat.toQuiver Y Z}
    {h : @Quiver.Hom C instCat.toQuiver Z (shift.functor.obj X)},
    Dist g h (@Neg.neg _ (@Preadditive.homGroup C instCat instPreadd _ _).toNeg (shift.functor.map f)) →
    Dist f g h
  tr3 : ∀ {X Y Z X' Y' Z' : C}
    {f : @Quiver.Hom C instCat.toQuiver X Y} {g : @Quiver.Hom C instCat.toQuiver Y Z}
    {h : @Quiver.Hom C instCat.toQuiver Z (shift.functor.obj X)}
    {f' : @Quiver.Hom C instCat.toQuiver X' Y'} {g' : @Quiver.Hom C instCat.toQuiver Y' Z'}
    {h' : @Quiver.Hom C instCat.toQuiver Z' (shift.functor.obj X')},
    Dist f g h → Dist f' g' h' →
    ∀ (α : @Quiver.Hom C instCat.toQuiver X X') (β : @Quiver.Hom C instCat.toQuiver Y Y'),
    @CategoryStruct.comp C instCat.toCategoryStruct _ _ _ f β =
      @CategoryStruct.comp C instCat.toCategoryStruct _ _ _ α f' →
    ∃ γ : @Quiver.Hom C instCat.toQuiver Z Z',
      @CategoryStruct.comp C instCat.toCategoryStruct _ _ _ g γ =
        @CategoryStruct.comp C instCat.toCategoryStruct _ _ _ β g' ∧
      @CategoryStruct.comp C instCat.toCategoryStruct _ _ _ h (shift.functor.map α) =
        @CategoryStruct.comp C instCat.toCategoryStruct _ _ _ γ h'

/-- From Verdier's axioms TR1–TR3: zero composition, exactness of `Hom(W, -)` and `Hom(-, W)`,
the triangulated Five Lemma, cone uniqueness up to isomorphism, and non-uniqueness of TR3
fill-in morphisms. -/
theorem main : (∀ (V : VerdierCat.{v, u}), letI := V.instCat; letI := V.instPreadd; (∀ {X Y Z : V.C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ V.shift.functor.obj X}, V.Dist f g h → f ≫ g = 0 ∧ g ≫ h = 0) ∧ (∀ {W X Y Z : V.C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ V.shift.functor.obj X}, V.Dist f g h → ∀ u : W ⟶ Y, u ≫ g = 0 ↔ ∃ v : W ⟶ X, v ≫ f = u) ∧ (∀ {W X Y Z : V.C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ V.shift.functor.obj X}, V.Dist f g h → ∀ u : Y ⟶ W, f ≫ u = 0 ↔ ∃ v : Z ⟶ W, g ≫ v = u) ∧ (∀ {X Y Z X' Y' Z' : V.C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ V.shift.functor.obj X} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} {h' : Z' ⟶ V.shift.functor.obj X'}, V.Dist f g h → V.Dist f' g' h' → ∀ (α : X ⟶ X') (β : Y ⟶ Y') (γ : Z ⟶ Z'), IsIso α → IsIso β → f ≫ β = α ≫ f' → g ≫ γ = β ≫ g' → h ≫ V.shift.functor.map α = γ ≫ h' → IsIso γ) ∧ (∀ {X Y Z₁ Z₂ : V.C} {f : X ⟶ Y} {g₁ : Y ⟶ Z₁} {h₁ : Z₁ ⟶ V.shift.functor.obj X} {g₂ : Y ⟶ Z₂} {h₂ : Z₂ ⟶ V.shift.functor.obj X}, V.Dist f g₁ h₁ → V.Dist f g₂ h₂ → Nonempty (Z₁ ≅ Z₂))) ∧ (∀ (A : Type u) [AddCommGroup A], Nontrivial A → ∃ (γ₁ γ₂ : A →+ A), γ₁ ≠ γ₂ ∧ (0 : A →+ A).comp γ₁ = (0 : A →+ A) ∧ (0 : A →+ A).comp γ₂ = (0 : A →+ A) ∧ γ₁.comp (0 : A →+ A) = (0 : A →+ A) ∧ γ₂.comp (0 : A →+ A) = (0 : A →+ A)) := by sorry

end OMA.S_mo_257103
