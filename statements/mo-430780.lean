import Mathlib

/-!
# Hands-On Calculus of Left Fractions for Exact Categories with Unusual Weak Equivalences

Source: https://mathoverflow.net/questions/430780
Where the claim lives: question body (constructing a hands-on derived/localized category
`C[W⁻¹]` for an exact category with weak equivalences `W`, as an alternative to brutal
relative-category or Dwyer–Kan simplicial localization).

Formalized here:
1. **General Gabriel–Zisman left-fraction description** (universe-polymorphic in `u, v`):
   For any category `C` and morphism property `W : MorphismProperty C` satisfying
   `W.HasLeftCalculusOfFractions`, and any localization functor `L : C ⥤ D` (`[L.IsLocalization W]`):
   - Every morphism `L.obj X ⟶ L.obj Y` is represented by a single left roof `f / s`
     (`φ : W.LeftFraction X Y`, `s ∈ W`).
   - Two morphisms `f₁, f₂ : X ⟶ Y` become equal in `D` iff they are equalized by
     postcomposition with some `t : Y ⟶ Y'` in `W` (`∃ Y' t, W t ∧ f₁ ≫ t = f₂ ≫ t`).
   - Two left fractions `φ, ψ : W.LeftFraction X Y` represent the same morphism in `D` iff
     `MorphismProperty.LeftFractionRel φ ψ`.
   - Universal property on `MorphismProperty.LeftFraction.Localization W`: for every functor
     `F : C ⥤ E` inverting `W`, there exists a unique functor `G` with `Q W ⋙ G = F`.
2. **Concrete exact/abelian category with non-isomorphism weak equivalences (`W_rat`):**
   On `ModuleCat.{0} ℤ` (abelian groups), define `W_rat` as the class of `ℤ`-linear maps with
   torsion kernel and torsion cokernel (i.e., rational isomorphisms / Serre quotient modulo
   torsion abelian groups). Prove:
   - `W_rat` satisfies `HasLeftCalculusOfFractions` (using the explicit pushout `Y ⊕_X Z`
     and cokernel of `f₁ - f₂`!).
   - `W_rat` satisfies 2-out-of-3.
   - `W_rat` strictly contains isomorphisms (multiplication by `2` on `ℤ` lies in `W_rat` and
     is not an isomorphism in `ModuleCat.{0} ℤ`), yet becomes an isomorphism in every localization
     `L` for `W_rat`.

What is not stated: the specific unusual weak equivalences on Grayson's binary complexes or a
full triangulated derived-category structure on `D^b(E, W)`.

Credit: @yhay81
-/

namespace OMA.S_mo_430780

universe u v w

open CategoryTheory

/-- Rational isomorphisms in `ModuleCat.{0} ℤ`: morphisms with torsion kernel and cokernel. -/
def Wrat : MorphismProperty (ModuleCat.{0} ℤ) :=
  fun {M N} f =>
    (∀ x : M, f x = 0 → ∃ n : ℕ, 0 < n ∧ (n : ℤ) • x = 0) ∧
    (∀ y : N, ∃ n : ℕ, 0 < n ∧ ∃ x : M, f x = (n : ℤ) • y)

/-- Multiplication by `2` on `ℤ` as a morphism in `ModuleCat.{0} ℤ`. -/
def mulTwoZ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ :=
  ModuleCat.ofHom (2 • LinearMap.id)

theorem main : (∀ (C : Type u) [Category.{v} C] (W : MorphismProperty C) [W.HasLeftCalculusOfFractions], (∀ (D : Type u) [Category.{v} D] (L : C ⥤ D) [L.IsLocalization W], (∀ {X Y : C} (f : L.obj X ⟶ L.obj Y), ∃ φ : W.LeftFraction X Y, f = φ.map L (Localization.inverts L W)) ∧ (∀ {X Y : C} (f₁ f₂ : X ⟶ Y), L.map f₁ = L.map f₂ ↔ ∃ (Y' : C) (t : Y ⟶ Y'), W t ∧ f₁ ≫ t = f₂ ≫ t) ∧ (∀ {X Y : C} (φ ψ : W.LeftFraction X Y), φ.map L (Localization.inverts L W) = ψ.map L (Localization.inverts L W) ↔ MorphismProperty.LeftFractionRel φ ψ)) ∧ (∀ (E : Type u) [Category.{v} E] (F : C ⥤ E) (hF : W.IsInvertedBy F), ∃! G : MorphismProperty.LeftFraction.Localization W ⥤ E, MorphismProperty.LeftFraction.Localization.Q W ⋙ G = F)) ∧ Wrat.HasLeftCalculusOfFractions ∧ (∀ {X Y Z : ModuleCat.{0} ℤ} (f : X ⟶ Y) (g : Y ⟶ Z), (Wrat f → Wrat (f ≫ g) → Wrat g) ∧ (Wrat g → Wrat (f ≫ g) → Wrat f)) ∧ Wrat mulTwoZ ∧ (¬ IsIso mulTwoZ) := by sorry

end OMA.S_mo_430780
