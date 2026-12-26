import Mathlib

/-!
# Orthogonal Decomposition `H² = NS ⊕ T(X)` and K3 Lattice Numerics

Source: https://mathoverflow.net/questions/483047 (question body on whether
motives of K3 surfaces are of abelian type via the Kuga–Satake construction
and the transcendental summand inside `H²(X)`).

For any field `K`, finite-dimensional `K`-vector space `V` (modeling
`H²(X, ℚ)`), symmetric bilinear form `B : V →ₗ[K] V →ₗ[K] K`, and subspace
`NS : Submodule K V` on which `B` is nondegenerate
(`∀ v ∈ NS, (∀ w ∈ NS, B v w = 0) → v = 0`), define the orthogonal complement
`T := {v : V | ∀ w ∈ NS, B v w = 0}` (the transcendental lattice). This
statement formalizes:
1. **Direct-sum splitting:** `T` is a submodule of `V`, `IsCompl NS T`, and
   `Module.finrank K NS + Module.finrank K T = Module.finrank K V`.
2. **Nondegeneracy on `T`:** if `B` is nondegenerate on `V`, then `B` is also
   nondegenerate on `T` (`∀ v ∈ T, (∀ w ∈ T, B v w = 0) → v = 0`).
3. **K3 `H²` numerics:** `1 + 20 + 1 = 22`, signature `3 - 19 = -16`,
   topological Euler characteristic `1 + 0 + 22 + 0 + 1 = 24`, and whenever
   `Module.finrank K V = 22` and `1 ≤ Module.finrank K NS ≤ 20`, the
   transcendental rank satisfies `2 ≤ Module.finrank K T ∧ Module.finrank K T ≤ 21`.

What is not formalized: Chow motives of K3 surfaces, Clifford algebras,
Kuga–Satake abelian varieties, or Kimura finite-dimensionality.

Credit: @yhay81
-/

namespace OMA.S_mo_483047

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] (B : V →ₗ[K] V →ₗ[K] K), (∀ x y : V, B x y = B y x) → (∀ x : V, (∀ y : V, B x y = 0) → x = 0) → ∀ (NS : Submodule K V), (∀ x ∈ NS, (∀ y ∈ NS, B x y = 0) → x = 0) → let T : Submodule K V := { carrier := {v | ∀ w ∈ NS, B v w = 0}, add_mem' := fun ha hb w hw ↦ by rw [map_add, LinearMap.add_apply, ha w hw, hb w hw, add_zero], zero_mem' := fun w _ ↦ by simp, smul_mem' := fun c x hx w hw ↦ by rw [map_smul, LinearMap.smul_apply, hx w hw, smul_zero] }; IsCompl NS T ∧ Module.finrank K NS + Module.finrank K T = Module.finrank K V ∧ (∀ v ∈ T, (∀ w ∈ T, B v w = 0) → v = 0) ∧ (Module.finrank K V = 22 → 1 ≤ Module.finrank K NS → Module.finrank K NS ≤ 20 → 2 ≤ Module.finrank K T ∧ Module.finrank K T ≤ 21) ∧ (1 + 20 + 1 = 22 ∧ (3 : ℤ) - 19 = -16 ∧ 1 + 0 + 22 + 0 + 1 = 24) := by sorry

end OMA.S_mo_483047
