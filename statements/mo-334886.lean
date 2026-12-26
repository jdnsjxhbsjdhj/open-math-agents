import Mathlib

/-!
# Čech Nerve Kernel Pairs, Split Coequalizers, and Chart Covers (MO 334886)

Source: https://mathoverflow.net/q/334886
Claims live in Question body and Comment C[0]:
- Question asks whether a derived manifold can always be written as a homotopy colimit of
  principal (affine) derived manifolds.
- Comment C[0] notes that since Spivak's affine derived manifolds are principal derived manifolds,
  one can write a manifold/derived manifold as the (homotopy) colimit of the Čech nerve of a
  cover by affine charts.

Conventions mapped to Mathlib:
- In any category `𝒞 : Type u` (`[Category.{v} 𝒞]`), given a morphism `f : U ⟶ X` and its kernel
  pair pullback square `IsPullback p₁ p₂ f f` (`p₁, p₂ : P ⟶ U`, the degree-1 stage of the Čech
  nerve `U_• → X`):
  1. **Reflexive symmetric structure of the Čech nerve**: there exists a unique diagonal section
     `δ : U ⟶ P` (`δ ≫ p₁ = 𝟙 U ∧ δ ≫ p₂ = 𝟙 U`) and a unique swap involution `τ : P ⟶ P`
     (`τ ≫ p₁ = p₂ ∧ τ ≫ p₂ = p₁ ∧ τ ≫ τ = 𝟙 P`).
  2. **Effective / split coequalizer**: whenever `f : U ⟶ X` admits a section `s : X ⟶ U`
     (`s ≫ f = 𝟙 X`), the cofork `Cofork.ofπ f hpb.w` is a colimit (coequalizer) of `(p₁, p₂)`,
     and this colimit is absolute (preserved by every functor `F : 𝒞 ⥤ 𝒟`).
  3. **Canonical quotient description for covers in `Type u`**: for any surjective map
     `f : U → X` (modeling a covering map by charts), `X` is the exact coequalizer of the kernel
     pair `{(u₁, u₂) : U × U // f u₁ = f u₂} ⇉ U` (every `g : U → Z` constant on fibers factors
     uniquely through `f`), and `X` is canonically equivalent to the quotient of `U` by the
     equivalence relation `f u₁ = f u₂`.
  4. **Sharpness witness**: if `f : U → X` is not surjective (`PEmpty → PUnit`), then `f` fails
     to be a coequalizer of its kernel pair.

What is not stated: the `∞`-categorical homotopy colimit of the full simplicial Čech nerve in
Spivak's `∞`-category of derived manifolds, or existence of good covers by principal derived
manifolds.

Credit: @yhay81
-/

universe u v u₂ v₂

namespace OMA.S_mo_334886

open CategoryTheory Limits

/-- Diagonal and swap involution of a kernel pair, absolute split coequalizer property when `f`
has a section, effective-epimorphism coequalizer and quotient equivalence for surjective maps in
`Type u`, and a non-surjective sharpness witness. -/
theorem main : (∀ (𝒞 : Type u) [Category.{v} 𝒞] {P U X : 𝒞} (p₁ p₂ : P ⟶ U) (f : U ⟶ X) (hpb : IsPullback p₁ p₂ f f), (∃! δ : U ⟶ P, δ ≫ p₁ = 𝟙 U ∧ δ ≫ p₂ = 𝟙 U) ∧ (∃! τ : P ⟶ P, τ ≫ p₁ = p₂ ∧ τ ≫ p₂ = p₁) ∧ (∀ τ : P ⟶ P, τ ≫ p₁ = p₂ → τ ≫ p₂ = p₁ → τ ≫ τ = 𝟙 P) ∧ (∀ s : X ⟶ U, s ≫ f = 𝟙 X → Nonempty (IsColimit (Cofork.ofπ f hpb.w)) ∧ ∀ (𝒟 : Type u₂) [Category.{v₂} 𝒟] (F : 𝒞 ⥤ 𝒟), Nonempty (IsColimit (Cofork.ofπ (F.map f) (by rw [← F.map_comp, hpb.w, F.map_comp] : F.map p₁ ≫ F.map f = F.map p₂ ≫ F.map f))))) ∧ (∀ {U X : Type u} (f : U → X), Function.Surjective f → (∀ (Z : Type u) (g : U → Z), (∀ a : {q : U × U // f q.1 = f q.2}, g a.1.1 = g a.1.2) → ∃! h : X → Z, ∀ u : U, h (f u) = g u) ∧ Nonempty (Quotient (Setoid.ker f) ≃ X)) ∧ ∃ (U X : Type) (f : U → X), ¬ ∀ (Z : Type) (g : U → Z), (∀ a : {q : U × U // f q.1 = f q.2}, g a.1.1 = g a.1.2) → ∃! h : X → Z, ∀ u : U, h (f u) = g u := by sorry

end OMA.S_mo_334886
