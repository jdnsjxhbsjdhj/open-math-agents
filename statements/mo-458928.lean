import Mathlib

/-!
# Inertia-Invariants Functor `V ↦ V^I` on Representations of `G × H`

Source: https://mathoverflow.net/questions/458928 (question body on Scholze's
nearby cycles functor `R_{I_K} : D^b(Rep(G_K × H)) → D^b(Rep(G_k × H))` for a
local field `K` with inertia group `I_K ⊴ G_K` and residue Galois group
`G_k ≅ G_K / I_K`).

This statement formalizes the exact `H^0` core of `R_{I_K}`: for any field `K`,
vector spaces `U, V, W`, groups `G, H`, normal subgroup `I : Subgroup G`
(`[I.Normal]`), and linear representation `ρ : G × H →* (V →ₗ[K] V)`:
1. **Stability and factorization through `(G ⧸ I) × H`:** the inertia-invariant
   subspace `V^I := {v : V | ∀ i ∈ I, ρ (i, 1) v = v}` is a `K`-submodule of `V`
   preserved by every `(g, h) : G × H`, and the action of `(g, h)` on `V^I`
   depends only on `(QuotientGroup.mk g, h) : (G ⧸ I) × H`.
2. **Left exactness of `(-)^I`:** for any `I`-equivariant `K`-linear maps
   `f : U →ₗ[K] V` and `g : V →ₗ[K] W` with `Function.Injective f` and
   `LinearMap.range f = LinearMap.ker g`, the restriction of `f` to `U^I → V^I`
   is injective and its image equals the kernel of `g` restricted to `V^I → W^I`.

What is not formalized: continuous `ℓ`-adic representations, profinite Galois
groups, or derived functors `R^q_{I_K}` in `D^b`.

Credit: @yhay81
-/

namespace OMA.S_mo_458928

theorem main : (∀ (K V G H : Type) [Field K] [AddCommGroup V] [Module K V] [Group G] [Group H] (I : Subgroup G) [I.Normal] (ρ : G × H →* (V →ₗ[K] V)), let VI : Submodule K V := { carrier := {v | ∀ i : G, i ∈ I → ρ (i, 1) v = v}, add_mem' := fun ha hb i hi ↦ by rw [map_add, ha i hi, hb i hi], zero_mem' := fun _ _ ↦ map_zero _, smul_mem' := fun c _ ha i hi ↦ by rw [map_smul, ha i hi] }; (∀ (g : G) (h : H) (v : V), v ∈ VI → ρ (g, h) v ∈ VI) ∧ (∀ (g₁ g₂ : G) (h : H) (v : V), (QuotientGroup.mk g₁ : G ⧸ I) = QuotientGroup.mk g₂ → v ∈ VI → ρ (g₁, h) v = ρ (g₂, h) v)) ∧ (∀ (K U V W G : Type) [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Group G] (I : Subgroup G) (ρU : G →* (U →ₗ[K] U)) (ρV : G →* (V →ₗ[K] V)) (ρW : G →* (W →ₗ[K] W)) (f : U →ₗ[K] V) (g : V →ₗ[K] W), Function.Injective f → LinearMap.range f = LinearMap.ker g → (∀ i ∈ I, ∀ u, f (ρU i u) = ρV i (f u)) → (∀ i ∈ I, ∀ v, g (ρV i v) = ρW i (g v)) → (∀ u₁ u₂, f u₁ = f u₂ → u₁ = u₂) ∧ (∀ v : V, (∀ i ∈ I, ρV i v = v) → (g v = 0 ↔ ∃ u : U, (∀ i ∈ I, ρU i u = u) ∧ f u = v))) := by sorry

end OMA.S_mo_458928
