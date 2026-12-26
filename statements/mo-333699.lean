import Mathlib

/-!
# Deligne's Weight-Monodromy Filtration for Nilpotent `N` with `N² = 0`

Source: https://mathoverflow.net/questions/333699 (question body comparing
the Galois-theoretic and Hodge-theoretic weight-monodromy filtrations induced
by a nilpotent monodromy operator `N`).

For any field `K`, `K`-vector space `V`, and linear operator `N : V →ₗ[K] V`
with `N.comp N = 0`, the canonical three-step filtration
`0 = M₋₂ ≤ M₋₁ = LinearMap.range N ≤ M₀ = LinearMap.ker N ≤ M₁ = ⊤`
satisfies:
1. **Nesting and weight shift `-2`:** `LinearMap.range N ≤ LinearMap.ker N`,
   `∀ v ∈ LinearMap.ker N, N v = 0`, and `∀ v : V, N v ∈ LinearMap.range N`.
2. **Hard Lefschetz isomorphism `gr₁^M V ≃ₗ[K] gr₋₁^M V`:** `N` induces a
   `K`-linear isomorphism `(V ⧸ LinearMap.ker N) ≃ₗ[K] LinearMap.range N`, and
   for finite-dimensional `V`, `Module.finrank K (LinearMap.range N) + Module.finrank K (LinearMap.ker N) = Module.finrank K V`
   with `2 * Module.finrank K (LinearMap.range N) ≤ Module.finrank K V`.
3. **Uniqueness:** any pair of submodules `W₁, W₀ : Submodule K V` satisfying
   `W₁ ≤ W₀`, `∀ v ∈ W₀, N v = 0`, `∀ v : V, N v ∈ W₁`,
   `∀ w ∈ W₁, ∃ v : V, N v = w`, and `∀ v : V, N v = 0 → v ∈ W₀` must equal
   `W₁ = LinearMap.range N` and `W₀ = LinearMap.ker N`.

What is not formalized: higher nilpotency orders `N^{k+1} = 0` (`k ≥ 2`),
`ℓ`-adic inertia representations, or comparison of Galois and Hodge
weight-monodromy filtrations.

Credit: @yhay81
-/

namespace OMA.S_mo_333699

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (N : V →ₗ[K] V), N.comp N = 0 → (LinearMap.range N ≤ LinearMap.ker N ∧ (∀ v ∈ LinearMap.ker N, N v = 0) ∧ (∀ v : V, N v ∈ LinearMap.range N)) ∧ Nonempty ((V ⧸ LinearMap.ker N) ≃ₗ[K] LinearMap.range N) ∧ (Module.Finite K V → Module.finrank K (LinearMap.range N) + Module.finrank K (LinearMap.ker N) = Module.finrank K V ∧ 2 * Module.finrank K (LinearMap.range N) ≤ Module.finrank K V) ∧ (∀ W₁ W₀ : Submodule K V, W₁ ≤ W₀ → (∀ v ∈ W₀, N v = 0) → (∀ v : V, N v ∈ W₁) → (∀ w ∈ W₁, ∃ v : V, N v = w) → (∀ v : V, N v = 0 → v ∈ W₀) → W₁ = LinearMap.range N ∧ W₀ = LinearMap.ker N) := by sorry

end OMA.S_mo_333699
