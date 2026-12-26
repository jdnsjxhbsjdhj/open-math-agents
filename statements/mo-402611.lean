import Mathlib

/-!
# Base-Change Stability of Induced Analytic Structures and Open Immersions (MO 402611)

Source: https://mathoverflow.net/q/402611
Claims live in Question body and Comment C[0]:
- Question defines an analytic ring map `A → B` to be "proper" if the analytic structure of `B` is
  induced from `A`, i.e., `B = A ⊗_{A_} B_`, observes that this property is clearly stable under
  base change, and notes that when `f_*` commutes with tensoring one names it `f_!` and takes its
  right adjoint `f^!`.
- Comment C[0] notes that in the canonical compactification picture, an "open immersion" is
  characterized by the existence of a left adjoint `j_! ⊣ j^*` of pullback `j^*`.

Conventions mapped to Mathlib:
1. Categorical pushout stability (modeling `B = A ⊗_{A_} B_` in any category `𝒞`): if a square
   `A_ → A, A_ → B_, A → B, B_ → B` is a pushout (`CategoryTheory.IsPushout`), then pasting with
   any pushout square `A → B, A → C, B → D, C → D` yields a pushout square `A_ → B_, A_ → C,
   B_ → D, C → D` (`IsPushout.paste_horiz` / `IsPushout.paste_vert`).
2. Commutative-algebra base-change cancellation: for any commutative ring `R : Type u`, any
   `R`-algebras `A, B₀, C : Type u` with an `R`-algebra map `A →ₐ[R] C` (giving `[Algebra A C]`),
   the base change of the induced algebra `A ⊗[R] B₀` along `A → C` is canonically `C`-algebra
   isomorphic to `C ⊗[R] B₀`: `C ⊗[A] (A ⊗[R] B₀) ≃ₐ[C] C ⊗[R] B₀`.
3. Open immersions as functors admitting a left adjoint `j_! ⊣ j^*`:
   - Identity `𝟭 𝒞` admits left adjoint `𝟭 𝒞` with isomorphism unit.
   - Composition stability: if `j₁^* : ℰ ⥤ 𝒟` and `j₂^* : 𝒟 ⥤ 𝒞` admit left adjoints `j₁_!`, `j₂_!`,
     then `j₁^* ⋙ j₂^*` admits left adjoint `j₂_! ⋙ j₁_!` (and if both units are isomorphisms,
     the composite unit is an isomorphism).
   - Every functor with a left adjoint preserves all limits (`Adjunction.rightAdjoint_preservesLimits`)
     and every functor with a right adjoint preserves all colimits
     (`Adjunction.leftAdjoint_preservesColimits`).
4. Concrete open-immersion model on subsets/predicates: for any map `ι : U → X`, pullback
   `j^* P := P ∘ ι` has both a left adjoint `j_! Q x := ∃ u, ι u = x ∧ Q u` and a right adjoint
   `j_* Q x := ∀ u, ι u = x → Q u`, and when `ι` is injective the unit `Q ↔ j^* (j_! Q)` is an
   equivalence (fully faithful extension by zero).

What is not stated: the full theory of analytic rings / condensed anima `CondAni`, steady
morphisms, or the six-functor formalism on adic/analytic spaces.

Credit: @yhay81
-/

universe u v w₁ w₂ w₃

namespace OMA.S_mo_402611

open CategoryTheory

/-- Pushout base-change stability, commutative-algebra induced tensor cancellation, categorical
stability and (co)limit preservation for `j_! ⊣ j^*`, and predicate `j_! ⊣ j^* ⊣ j_*` for
open immersions. -/
theorem main : (∀ (𝒞 : Type u) [Category.{v} 𝒞] {A₀ B₀ A B C D : 𝒞} (i₀ : A₀ ⟶ B₀) (f : A₀ ⟶ A) (g : B₀ ⟶ B) (i₁ : A ⟶ B) (h : A ⟶ C) (k : B ⟶ D) (i₂ : C ⟶ D), IsPushout f i₀ i₁ g → IsPushout h i₁ i₂ k → IsPushout (f ≫ h) i₀ i₂ (g ≫ k)) ∧ (∀ (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A] (B₀ : Type u) [CommRing B₀] [Algebra R B₀] (C : Type u) [CommRing C] [Algebra R C] [Algebra A C] [IsScalarTower R A C], Nonempty (TensorProduct A C (TensorProduct R A B₀) ≃ₐ[C] TensorProduct R C B₀)) ∧ (∀ (𝒞 : Type w₁) [Category.{v} 𝒞] (𝒟 : Type w₂) [Category.{v} 𝒟] (ℰ : Type w₃) [Category.{v} ℰ], (Nonempty (𝟭 𝒞 ⊣ 𝟭 𝒞)) ∧ (∀ (j₁L : 𝒟 ⥤ ℰ) (j₁R : ℰ ⥤ 𝒟) (j₂L : 𝒞 ⥤ 𝒟) (j₂R : 𝒟 ⥤ 𝒞), (j₁L ⊣ j₁R) → (j₂L ⊣ j₂R) → Nonempty ((j₂L ⋙ j₁L) ⊣ (j₁R ⋙ j₂R)) ∧ (∀ (adj₁ : j₁L ⊣ j₁R) (adj₂ : j₂L ⊣ j₂R), IsIso adj₁.unit → IsIso adj₂.unit → IsIso (adj₂.comp adj₁).unit) ∧ Limits.PreservesColimitsOfSize.{v, v} j₁L ∧ Limits.PreservesLimitsOfSize.{v, v} j₁R)) ∧ (∀ (U X : Type u) (ι : U → X), (∀ (Q : U → Prop) (P : X → Prop), (∀ x, (∃ u, ι u = x ∧ Q u) → P x) ↔ (∀ u, Q u → P (ι u))) ∧ (∀ (P : X → Prop) (Q : U → Prop), (∀ u, P (ι u) → Q u) ↔ (∀ x, P x → ∀ u, ι u = x → Q u)) ∧ (Function.Injective ι → ∀ (Q : U → Prop) (u : U), (∃ u', ι u' = ι u ∧ Q u') ↔ Q u)) := by sorry

end OMA.S_mo_402611
