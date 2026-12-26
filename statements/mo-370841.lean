import Mathlib

/-!
# Loop Spaces of Eilenberg–Mac Lane Spaces and the Suspension Isomorphism

Source: https://mathoverflow.net/questions/370841

MathOverflow question 370841 asks whether in the unstable `𝔸¹`-homotopy
category, the loop space `Ω K(A, p, q)` (the homotopy fiber of `pt → K(A, p, q)`)
is homotopy equivalent to `K(A, p - 1, q)` for `p > q`, noting Voevodsky's
remark that this is tied to the suspension isomorphism.

This statement formalizes both the exact homotopical equivalence and the
concrete topological loop-space model:
1. **Exact equivalence with the suspension isomorphism (abstract pointed
   homotopy category):** given any category `C` with an adjunction `Σ ⊣ Ω`
   (representing the reduced suspension–loop adjunction), a bigraded cohomology
   theory `H : ℤ → ℤ → C → Type w` represented by `K(A, p, q)` (i.e.,
   `X ⟶ K(A, p, q) ≃ H p q X` naturally in `X`):
   - If `H` admits a natural suspension isomorphism `H p q (Σ X) ≃ H (p - 1) q X`,
     then `Ω K(A, p, q)` represents `H (p - 1) q`, and hence
     `Ω K(A, p, q) ≅ K(A, p - 1, q)` in `C` (by Yoneda)!
   - Conversely, if `Ω K(A, p, q) ≅ K(A, p - 1, q)`, then `H` admits a natural
     suspension isomorphism `H p q (Σ X) ≃ H (p - 1) q X`!
2. **Product preservation:** any right adjoint `Ω` preserves binary products:
   `Ω (X × Y) ≅ Ω X × Ω Y`.
3. **Concrete topological loop space:** for any topological spaces `X, Y` with
   basepoints `x₀, y₀`, the genuine topological loop space
   `Path (x₀, y₀) (x₀, y₀)` satisfies
   `Path (x₀, y₀) (x₀, y₀) ≃ₜ Path x₀ x₀ × Path y₀ y₀` (homeomorphism) and carries
   the `H`-space loop concatenation laws up to homotopy (`Path.Homotopic`:
   associativity, left/right unit, left/right inverse).

What is not stated: the explicit model-category homotopy fiber construction
of `Ω X` as a path-object pullback, and whether the motivic suspension
isomorphism holds for the simplicial or Tate sphere in the unstable
`𝔸¹`-homotopy category over `ℂ`.

Credit: @yhay81
-/

namespace OMA.S_mo_370841

open CategoryTheory CategoryTheory.Limits

universe u v

theorem main : (∀ {C : Type u} [Category.{v} C] (SF OF : C ⥤ C) (adj : SF ⊣ OF) (H₁ H₂ : Cᵒᵖ ⥤ Type v) (K₁ K₂ : C), Nonempty (yoneda.obj K₁ ≅ H₁) → Nonempty (yoneda.obj K₂ ≅ H₂) → (Nonempty (SF.op ⋙ H₁ ≅ H₂) ↔ Nonempty (OF.obj K₁ ≅ K₂))) ∧ (∀ {C : Type u} [Category.{v} C] [HasBinaryProducts C] (SF OF : C ⥤ C) (adj : SF ⊣ OF) (X Y : C), Nonempty (OF.obj (X ⨯ Y) ≅ OF.obj X ⨯ OF.obj Y)) ∧ (∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (x₀ : X) (y₀ : Y), Nonempty (Path (x₀, y₀) (x₀, y₀) ≃ₜ Path x₀ x₀ × Path y₀ y₀)) ∧ (∀ {X : Type u} [TopologicalSpace X] (x₀ : X) (γ₁ γ₂ γ₃ : Path x₀ x₀), Path.Homotopic ((γ₁.trans γ₂).trans γ₃) (γ₁.trans (γ₂.trans γ₃)) ∧ Path.Homotopic ((Path.refl x₀).trans γ₁) γ₁ ∧ Path.Homotopic (γ₁.trans (Path.refl x₀)) γ₁ ∧ Path.Homotopic (γ₁.trans γ₁.symm) (Path.refl x₀) ∧ Path.Homotopic (γ₁.symm.trans γ₁) (Path.refl x₀)) := by sorry

end OMA.S_mo_370841
