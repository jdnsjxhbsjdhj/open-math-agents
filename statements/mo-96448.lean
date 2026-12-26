import Mathlib

/-!
# `G`-Equivariant Homomorphisms `Hom_G(V, W)` and Endomorphism Subalgebra `End_G(V)`

Source: https://mathoverflow.net/questions/96448 (question body recalling
Tate's theorem `ℚ_ℓ ⊗ Hom_k(A, A') ≃ Hom_G(V_ℓ(A), V_ℓ(A'))` and asking about
abelian schemes over `𝔽_p`-schemes).

For any field `K`, group `G`, and `K`-representations `ρ : G →* (V ≃ₗ[K] V)`
and `σ : G →* (W ≃ₗ[K] W)` (modeling `V_ℓ(A)` and `V_ℓ(A')`):
1. `Hom_G(V, W) := {f : V →ₗ[K] W | ∀ g v, f (ρ g v) = σ g (f v)}` is a
   `Submodule K (V →ₗ[K] W)`.
2. Every `f ∈ Hom_G(V, W)` has `G`-invariant `LinearMap.ker f` and
   `LinearMap.range f`.
3. `End_G(V) := {f : Module.End K V | ∀ g v, f (ρ g v) = ρ g (f v)}` is a
   `Subalgebra K (Module.End K V)`.

What is not formalized: Tate's isogeny theorem for abelian varieties over
finite fields or abelian schemes over positive-characteristic base schemes.

Credit: @yhay81
-/

namespace OMA.S_mo_96448

theorem main : ∀ (K G V W : Type) [Field K] [Group G] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (ρ : G →* (V ≃ₗ[K] V)) (σ : G →* (W ≃ₗ[K] W)), (∃ H : Submodule K (V →ₗ[K] W), (∀ f, f ∈ H ↔ ∀ g v, f (ρ g v) = σ g (f v)) ∧ (∀ f ∈ H, (∀ g, ∀ v ∈ LinearMap.ker f, ρ g v ∈ LinearMap.ker f) ∧ (∀ g, ∀ w ∈ LinearMap.range f, σ g w ∈ LinearMap.range f))) ∧ (∃ E : Subalgebra K (Module.End K V), ∀ f, f ∈ E ↔ ∀ g v, f (ρ g v) = ρ g (f v)) := by sorry

end OMA.S_mo_96448
