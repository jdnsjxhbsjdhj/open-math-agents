import Mathlib

/-!
# Commuting Idempotent Projectors and Intersections of Ordinary Subspaces

Source: https://mathoverflow.net/questions/191148 (question body on the
intersection `M_k^{ord, ℓ} ∩ M_k^{ord, ℓ'}` of the images of Hida's ordinary
projectors `e_{ord, ℓ}` and `e_{ord, ℓ'}`).

This statement formalizes two exact linear-algebraic pillars:
1. **Idempotent direct-sum decomposition:** for any field `K`,
   finite-dimensional `K`-vector space `V`, and idempotent operator
   `e : V →ₗ[K] V` (`e.comp e = e`), we have
   `IsCompl (LinearMap.range e) (LinearMap.ker e)`,
   `Module.finrank K (LinearMap.range e) + Module.finrank K (LinearMap.ker e) = Module.finrank K V`,
   and `∀ v ∈ LinearMap.range e, e v = v`.
2. **Commuting idempotents project onto the intersection:** if
   `e₁ e₂ : V →ₗ[K] V` are commuting idempotents (`e₁.comp e₁ = e₁`,
   `e₂.comp e₂ = e₂`, `e₁.comp e₂ = e₂.comp e₁`), then `e₁.comp e₂` is
   idempotent, `LinearMap.range (e₁.comp e₂) = LinearMap.range e₁ ⊓ LinearMap.range e₂`,
   and `Module.finrank K (LinearMap.range e₁ ⊓ LinearMap.range e₂) + Module.finrank K (LinearMap.range e₁ ⊔ LinearMap.range e₂) = Module.finrank K (LinearMap.range e₁) + Module.finrank K (LinearMap.range e₂)`.

What is not formalized: modular forms of level `Γ_0(ℓ ℓ')`, `p`-adic limits
`lim U_ℓ^{n!}`, or the dimension of `M_k^{ord, ℓ} ∩ M_k^{ord, ℓ'}`.

Credit: @yhay81
-/

namespace OMA.S_mo_191148

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] (e₁ e₂ : V →ₗ[K] V), e₁.comp e₁ = e₁ → e₂.comp e₂ = e₂ → (IsCompl (LinearMap.range e₁) (LinearMap.ker e₁) ∧ Module.finrank K (LinearMap.range e₁) + Module.finrank K (LinearMap.ker e₁) = Module.finrank K V ∧ ∀ v ∈ LinearMap.range e₁, e₁ v = v) ∧ (e₁.comp e₂ = e₂.comp e₁ → (e₁.comp e₂).comp (e₁.comp e₂) = e₁.comp e₂ ∧ LinearMap.range (e₁.comp e₂) = LinearMap.range e₁ ⊓ LinearMap.range e₂ ∧ Module.finrank K (LinearMap.range e₁ ⊓ LinearMap.range e₂ : Submodule K V) + Module.finrank K (LinearMap.range e₁ ⊔ LinearMap.range e₂ : Submodule K V) = Module.finrank K (LinearMap.range e₁) + Module.finrank K (LinearMap.range e₂)) := by sorry

end OMA.S_mo_191148
