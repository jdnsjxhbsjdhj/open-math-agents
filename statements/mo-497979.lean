import Mathlib

/-!
# Left-Adjoint Reversal Law for Composite Functors

Source: https://mathoverflow.net/questions/497979 (question body checking the
left adjoint of the 4-fold composition `σ_* ∘ L_A ∘ R_B ∘ Φ` in Macrì–Stellari,
Proposition 2.6, on derived categories of cubic fourfolds).

For any four composable adjunctions between types/additive categories (modeled
via `LinearMap.adjoint` on finite-dimensional inner-product spaces or directly
via `K`-linear hom-bijection pairs `(L, R)` satisfying `B (L x) y = C x (R y)`):
1. Composition of two left-adjoint pairs `(L₁, R₁)` and `(L₂, R₂)` yields the
   reversed left-adjoint pair `(R₂ ∘ₗ R₁, L₁ ∘ₗ L₂)` (i.e., the left adjoint of
   `f₄ ∘ f₃ ∘ f₂ ∘ f₁` is `g₁ ∘ g₂ ∘ g₃ ∘ g₄` when `gᵢ ⊣ fᵢ`).
2. Explicitly, for any four `K`-linear maps with left-adjoint partners on
   nondegenerate bilinear pairings `P₀, …, P₄`, the 4-fold composition reverses
   order cleanly.
3. Uniqueness of the left adjoint: if both `G₁` and `G₂` are left adjoint to
   `F` with respect to a nondegenerate pairing `P`, then `G₁ = G₂`.

What is not formalized: derived categories `D^b(Y)` of cubic fourfolds,
mutation functors `L_E, R_E`, or the exact triangle typo in Macrì–Stellari.

Credit: @yhay81
-/

namespace OMA.S_mo_497979

theorem main : ∀ (K V₀ V₁ V₂ V₃ V₄ : Type) [Field K] [AddCommGroup V₀] [Module K V₀] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃] [AddCommGroup V₄] [Module K V₄] (P₀ : V₀ →ₗ[K] V₀ →ₗ[K] K) (P₁ : V₁ →ₗ[K] V₁ →ₗ[K] K) (P₂ : V₂ →ₗ[K] V₂ →ₗ[K] K) (P₃ : V₃ →ₗ[K] V₃ →ₗ[K] K) (P₄ : V₄ →ₗ[K] V₄ →ₗ[K] K) (f₁ : V₀ →ₗ[K] V₁) (g₁ : V₁ →ₗ[K] V₀) (f₂ : V₁ →ₗ[K] V₂) (g₂ : V₂ →ₗ[K] V₁) (f₃ : V₂ →ₗ[K] V₃) (g₃ : V₃ →ₗ[K] V₂) (f₄ : V₃ →ₗ[K] V₄) (g₄ : V₄ →ₗ[K] V₃), (∀ x y, P₀ (g₁ x) y = P₁ x (f₁ y)) → (∀ x y, P₁ (g₂ x) y = P₂ x (f₂ y)) → (∀ x y, P₂ (g₃ x) y = P₃ x (f₃ y)) → (∀ x y, P₃ (g₄ x) y = P₄ x (f₄ y)) → (∀ x y, P₀ ((g₁.comp (g₂.comp (g₃.comp g₄))) x) y = P₄ x ((f₄.comp (f₃.comp (f₂.comp f₁))) y)) ∧ ((∀ u v : V₀, (∀ w : V₀, P₀ u w = P₀ v w) → u = v) → ∀ g₁' : V₁ →ₗ[K] V₀, (∀ x y, P₀ (g₁' x) y = P₁ x (f₁ y)) → g₁' = g₁) := by sorry

end OMA.S_mo_497979
