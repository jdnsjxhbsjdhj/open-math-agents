import Mathlib

/-!
# Character Twists of Galois Representations: Subspace Invariance and Determinants

Source: https://mathoverflow.net/questions/379841 (question body on twisting
a Galois representation by a character `χ`, e.g. a Tate twist).

For any field `K`, group `G`, `K`-vector space `V`, representation
`ρ : G →* (V ≃ₗ[K] V)`, and `1`-dimensional character `χ : G →* Kˣ`:
1. The twisted map `ρχ(g)(v) := (χ g : K) • ρ g v` defines a group
   representation `ρχ : G →* (V ≃ₗ[K] V)`.
2. Twisting preserves the lattice of `G`-invariant subspaces: for every
   `W : Submodule K V`, `(∀ g, ∀ w ∈ W, ρ g w ∈ W) ↔ (∀ g, ∀ w ∈ W, ρχ g w ∈ W)`.
3. Untwisting by `χ⁻¹` recovers `ρ`: `(χ⁻¹ g : K) • ρχ g v = ρ g v`.
4. When `V` is finite-dimensional,
   `LinearMap.det (ρχ g).toLinearMap = (χ g : K) ^ (Module.finrank K V) * LinearMap.det (ρ g).toLinearMap`.

What is not formalized: Petrov's theorem that irreducible `p`-adic local systems
become de Rham after a Galois character twist.

Credit: @yhay81
-/

namespace OMA.S_mo_379841

theorem main : ∀ (K G V : Type) [Field K] [Group G] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : G →* (V ≃ₗ[K] V)) (χ : G →* Kˣ), ∃ ρχ : G →* (V ≃ₗ[K] V), (∀ g v, ρχ g v = (χ g : K) • ρ g v) ∧ (∀ W : Submodule K V, (∀ g, ∀ w ∈ W, ρ g w ∈ W) ↔ (∀ g, ∀ w ∈ W, ρχ g w ∈ W)) ∧ (∀ g v, ((χ⁻¹ g : Kˣ) : K) • ρχ g v = ρ g v) ∧ (∀ g, LinearMap.det (ρχ g).toLinearMap = (χ g : K) ^ Module.finrank K V * LinearMap.det (ρ g).toLinearMap) := by sorry

end OMA.S_mo_379841
