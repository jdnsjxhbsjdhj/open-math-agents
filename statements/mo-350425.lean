import Mathlib

/-!
# Distinguishing Representations by Character Tuples and Separating Families

Source: https://mathoverflow.net/questions/350425 (question body on whether
two `L`-parameters `ψ₁, ψ₂ : W_F → ᴸG` are determined up to equivalence by the
equivalence classes of `r_{-μ} ∘ ψ₁` and `r_{-μ} ∘ ψ₂` across single dominant
cocharacters `μ` versus tuples `(μ₁, …, μ_n)`).

This statement formalizes three exact representation-theoretic facts:
1. **Equivalence invariants:** for any group `G`, field `K`, and
   finite-dimensional `K`-linear representations `ρ₁ : G →* Module.End K V₁`
   and `ρ₂ : G →* Module.End K V₂`, if `e : V₁ ≃ₗ[K] V₂` intertwines `ρ₁` and
   `ρ₂`, then `LinearMap.trace K V₁ (ρ₁ g) = LinearMap.trace K V₂ (ρ₂ g)` and
   `LinearMap.det (ρ₁ g) = LinearMap.det (ρ₂ g)` for all `g : G`.
2. **Product-character compatibility:** for a family of representations
   `r : ι → G →* Module.End K V`, the trace of the tensor product representation
   of two finite-dimensional representations `ρ₁, ρ₂` at `g` equals the product
   `LinearMap.trace K V₁ (ρ₁ g) * LinearMap.trace K V₂ (ρ₂ g)` (linking single
   weights `μ` to tuples `(μ₁, …, μ_n)`).
3. **Separating families of homomorphisms:** two group homomorphisms
   `ψ₁, ψ₂ : G →* H` satisfy `∀ i : ι, (r i).comp ψ₁ = (r i).comp ψ₂` if and
   only if `∀ g : G, ψ₁ g * (ψ₂ g)⁻¹ ∈ ⋂ i : ι, ((r i).ker : Set H)`; hence
   if the joint kernel `⋂ i, (r i).ker` is trivial, agreement on the family
   forces `ψ₁ = ψ₂`.

What is not formalized: Langlands dual groups `ᴸG`, Kottwitz representations
`r_{-μ}`, Spin-group counterexamples for single `μ`, or moduli of shtukas.

Credit: @yhay81
-/

namespace OMA.S_mo_350425

theorem main : (∀ (G K V₁ V₂ : Type) [Group G] [Field K] [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁] [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂] (ρ₁ : G →* Module.End K V₁) (ρ₂ : G →* Module.End K V₂) (e : V₁ ≃ₗ[K] V₂), (∀ (g : G) (v : V₁), e (ρ₁ g v) = ρ₂ g (e v)) → ∀ g : G, LinearMap.trace K V₁ (ρ₁ g) = LinearMap.trace K V₂ (ρ₂ g) ∧ LinearMap.det (ρ₁ g) = LinearMap.det (ρ₂ g)) ∧ (∀ (K V₁ V₂ : Type) [Field K] [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁] [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂] (f : Module.End K V₁) (g : Module.End K V₂), LinearMap.trace K (TensorProduct K V₁ V₂) (TensorProduct.map f g) = LinearMap.trace K V₁ f * LinearMap.trace K V₂ g) ∧ (∀ (G H ι : Type) [Group G] [Group H] (P : ι → Type) [∀ i, Group (P i)] (r : ∀ i, H →* P i) (ψ₁ ψ₂ : G →* H), ((∀ i : ι, (r i).comp ψ₁ = (r i).comp ψ₂) ↔ (∀ g : G, ψ₁ g * (ψ₂ g)⁻¹ ∈ ⋂ i : ι, ((r i).ker : Set H))) ∧ ((⋂ i : ι, ((r i).ker : Set H)) = {1} → (∀ i : ι, (r i).comp ψ₁ = (r i).comp ψ₂) → ψ₁ = ψ₂)) := by sorry

end OMA.S_mo_350425
