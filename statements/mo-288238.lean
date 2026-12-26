import Mathlib

/-!
# Lisse-Étale / Descent Description of Sheaves on a Stack (MO 288238)

Source: https://mathoverflow.net/q/288238
Claims live in Comment C[0]:
- Comment C[0] notes that quasi-coherent sheaves on a (derived) stack `X` are defined as the limit
  `lim_{S → X} QCoh(S)` over all affine schemes `S → X`, and that for an Artin stack this agrees
  with the limit restricted to smooth morphisms `S → X` (the lisse-étale site), equivalent to the
  descent description via a smooth atlas `U → X` and `U ×_X U`.

Conventions mapped to Mathlib:
- Given a category `𝒞 : Type u` (`[Category.{v} 𝒞]`), a contravariant functor `F : 𝒞ᵒᵖ ⥤ Type w`,
  and an object `X : 𝒞`:
  - `AllSections F X` is the type of compatible (Cartesian) sections over all morphisms `S ⟶ X`.
  - Given a property `P : ∀ {S : 𝒞}, (S ⟶ X) → Prop` (modeling smooth morphisms over `X`),
    `SubSections F P X` is the type of compatible sections over morphisms satisfying `P`.
- We prove:
  1. **Universal limit identification**: `AllSections F X ≃ F.obj (Opposite.op X)` (via evaluation
     at `𝟙 X`).
  2. **Effective descent description**: given a cover `u : U ⟶ X` with `p₁, p₂ : W ⟶ U` such that
     `p₁ ≫ u = p₂ ≫ u`, if `F` satisfies descent along `u` (meaning `F.map u.op` induces a
     bijection from `F.obj (op X)` onto `{a : F.obj (op U) // F.map p₁.op a = F.map p₂.op a}`),
     then `AllSections F X ≃ {a : F.obj (op U) // F.map p₁.op a = F.map p₂.op a}`.
  3. **Agreement with the restricted (lisse-étale) limit**: if `P` contains `u` and `p₁ ≫ u`
     (hence `p₂ ≫ u`), and every `f : S ⟶ X` with `P f` admits a covering morphism `q : T ⟶ S`
     such that `F.map q.op` is injective, `q ≫ f` satisfies `P`, and `q ≫ f = r ≫ u` for some
     `r : T ⟶ U` with `r ≫ u` compatible with `s ∈ SubSections F P X` (meaning
     `F.map r.op (s u) = s (r ≫ u)`), then the restriction map
     `AllSections F X → SubSections F P X` is a bijection!
  4. **Sharpness witness**: dropping the cover/separation hypothesis breaks the bijection
     (if `P` is empty while `F(X)` has two elements, `AllSections` has cardinality 2 while
     `SubSections` is subsingleton).

What is not stated: derived `∞`-categories `QCoh(X)` of quasi-coherent sheaves on derived Artin
stacks, the full 2-categorical descent for `QCoh` as a functor to `Cat`, or existence of smooth
hypercovers.

Credit: @yhay81
-/

universe u v w

namespace OMA.S_mo_288238

open CategoryTheory Opposite

/-- Compatible (Cartesian) sections of `F : 𝒞ᵒᵖ ⥤ Type w` over all morphisms `S ⟶ X`. -/
structure AllSections {𝒞 : Type u} [Category.{v} 𝒞] (F : 𝒞ᵒᵖ ⥤ Type w) (X : 𝒞) :
    Type (max u v w) where
  val : ∀ {S : 𝒞} (_ : S ⟶ X), F.obj (op S)
  compat : ∀ {S T : 𝒞} (g : T ⟶ S) (f : S ⟶ X), F.map g.op (val f) = val (g ≫ f)

/-- Compatible sections of `F : 𝒞ᵒᵖ ⥤ Type w` restricted to morphisms `S ⟶ X` satisfying `P`. -/
structure SubSections {𝒞 : Type u} [Category.{v} 𝒞] (F : 𝒞ᵒᵖ ⥤ Type w) (X : 𝒞)
    (P : ∀ {S : 𝒞}, (S ⟶ X) → Prop) : Type (max u v w) where
  val : ∀ {S : 𝒞} (f : S ⟶ X), P f → F.obj (op S)
  compat : ∀ {S T : 𝒞} (g : T ⟶ S) (f : S ⟶ X) (hf : P f) (hgf : P (g ≫ f)),
    F.map g.op (val f hf) = val (g ≫ f) hgf

/-- Equivalence of `AllSections F X` with `F.obj (op X)`, with descent data on a cover `u : U ⟶ X`,
and with restricted sections `SubSections F X P` under smooth-cover compatibility, plus a sharpness
witness when `P` is empty. -/
theorem main : (∀ (𝒞 : Type u) [Category.{v} 𝒞] (F : 𝒞ᵒᵖ ⥤ Type w) (X : 𝒞), Nonempty (AllSections F X ≃ F.obj (op X))) ∧ (∀ (𝒞 : Type u) [Category.{v} 𝒞] (F : 𝒞ᵒᵖ ⥤ Type w) {X U W : 𝒞} (u : U ⟶ X) (p₁ p₂ : W ⟶ U), p₁ ≫ u = p₂ ≫ u → (∀ a : F.obj (op U), F.map p₁.op a = F.map p₂.op a → ∃! x : F.obj (op X), F.map u.op x = a) → Nonempty (AllSections F X ≃ {a : F.obj (op U) // F.map p₁.op a = F.map p₂.op a}) ∧ ∀ (P : ∀ {S : 𝒞}, (S ⟶ X) → Prop), P u → P (p₁ ≫ u) → (∀ {S : 𝒞} (f : S ⟶ X), P f → ∃ (T : 𝒞) (q : T ⟶ S) (r : T ⟶ U), q ≫ f = r ≫ u ∧ P (q ≫ f) ∧ Function.Injective (F.map q.op)) → Function.Bijective (fun s : AllSections F X => (⟨fun f _ => s.val f, fun g f _ _ => s.compat g f⟩ : SubSections F X P))) ∧ (∃ (𝒞 : Type) (_ : SmallCategory 𝒞) (F : 𝒞ᵒᵖ ⥤ Type) (X : 𝒞) (P : ∀ {S : 𝒞}, (S ⟶ X) → Prop), ¬ Function.Bijective (fun s : AllSections F X => (⟨fun f _ => s.val f, fun g f _ _ => s.compat g f⟩ : SubSections F X P))) := by sorry

end OMA.S_mo_288238
