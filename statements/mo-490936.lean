import Mathlib

/-!
# Quotient Dual, Annihilator of `Lie(P)`, and Contragredient Action on `1`-Forms

Source: https://mathoverflow.net/questions/490936 (question body on automorphic
vector bundles on Shimura varieties pulled back from `G_ℂ / P_ℂ`, and comments
clarifying that the bundle of `1`-forms is the dual of `Lie(G) / Lie(P)`).

This statement formalizes two exact linear-algebraic pillars:
1. **Cotangent space duality `(V ⧸ P)^* ≃ P^⊥` and dimension formula:** for any
   field `K`, finite-dimensional `K`-vector space `V`, and subspace `P ≤ V`,
   `Module.Dual K (V ⧸ P)` is `K`-linearly equivalent to `P.dualAnnihilator`,
   and `Module.finrank K (Module.Dual K (V ⧸ P)) + Module.finrank K P = Module.finrank K V`.
2. **Induced contragredient action of `P`-stabilizing automorphisms:** for any
   group `G` acting linearly on `V` via `ρ : G →* (V ≃ₗ[K] V)` preserving `P`
   (`∀ g, ∀ v ∈ P, ρ g v ∈ P`), the contragredient action `(g • f)(v) = f(ρ g⁻¹ v)`
   preserves `P.dualAnnihilator` and satisfies the group-action axioms
   `(1 • f = f)` and `((g * h) • f = g • (h • f))`.

What is not formalized: Shimura varieties, canonical models, or very ampleness
of automorphic line bundles.

Credit: @yhay81
-/

namespace OMA.S_mo_490936

theorem main : (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] (P : Submodule K V), Nonempty (Module.Dual K (V ⧸ P) ≃ₗ[K] P.dualAnnihilator) ∧ Module.finrank K (Module.Dual K (V ⧸ P)) + Module.finrank K P = Module.finrank K V) ∧ (∀ (K V G : Type) [Field K] [AddCommGroup V] [Module K V] [Group G] (P : Submodule K V) (ρ : G →* (V ≃ₗ[K] V)), (∀ (g : G) (v : V), v ∈ P → ρ g v ∈ P) → (∀ (g : G) (f : Module.Dual K V), f ∈ P.dualAnnihilator → f.comp (ρ g⁻¹).toLinearMap ∈ P.dualAnnihilator) ∧ (∀ f : Module.Dual K V, f.comp (ρ 1⁻¹).toLinearMap = f) ∧ (∀ (g h : G) (f : Module.Dual K V), f.comp (ρ (g * h)⁻¹).toLinearMap = (f.comp (ρ h⁻¹).toLinearMap).comp (ρ g⁻¹).toLinearMap)) := by sorry

end OMA.S_mo_490936
