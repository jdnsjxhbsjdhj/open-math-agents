import Mathlib

/-!
# Combining Poincaré Duality and Tate–Nakayama Duality

Source: https://mathoverflow.net/questions/508589 (question body on combining
Poincaré duality in degree `q ↔ 2 - q` and Tate–Nakayama local duality in
degree `p ↔ 2 - p` to obtain a perfect pairing between `H^i` and `H^{4-i}_c`).

This statement formalizes the algebraic core:
1. Degree arithmetic: for all `p, q, i : ℕ` with `p ≤ 2`, `q ≤ 2`, and
   `p + q = i`, we have `i ≤ 4` and `(2 - p) + (2 - q) = 4 - i`.
2. Perfect-pairing composition (double duality): given finite-dimensional
   `K`-vector spaces `A, B, D` with linear equivalences
   `tn : A ≃ₗ[K] Module.Dual K B` (Tate–Nakayama duality) and
   `pd : D ≃ₗ[K] B` (induced from Poincaré duality), there is a canonical
   nondegenerate bilinear pairing `pair : A →ₗ[K] D →ₗ[K] K` given by
   `pair a d = tn a (pd d)` whose left and right adjoints are both linear
   isomorphisms (`A ≃ₗ[K] Module.Dual K D` and `D ≃ₗ[K] Module.Dual K A`).

What is not formalized: étale cohomology of curves over `p`-adic fields,
Hochschild–Serre spectral sequences, or cup-product compatibility.

Credit: @yhay81
-/

namespace OMA.S_mo_508589

theorem main : (∀ p q i : ℕ, p ≤ 2 → q ≤ 2 → p + q = i → i ≤ 4 ∧ (2 - p) + (2 - q) = 4 - i) ∧ (∀ (K A B D : Type) [Field K] [AddCommGroup A] [Module K A] [Module.Finite K A] [AddCommGroup B] [Module K B] [Module.Finite K B] [AddCommGroup D] [Module K D] [Module.Finite K D] (tn : A ≃ₗ[K] Module.Dual K B) (pd : D ≃ₗ[K] B), let pair : A →ₗ[K] Module.Dual K D := { toFun := fun a ↦ (tn a).comp pd.toLinearMap, map_add' := fun a₁ a₂ ↦ by ext d; simp, map_smul' := fun r a ↦ by ext d; simp }; Function.Bijective pair ∧ Function.Bijective pair.flip ∧ (∀ a : A, (∀ d : D, pair a d = 0) → a = 0) ∧ (∀ d : D, (∀ a : A, pair a d = 0) → d = 0)) := by sorry

end OMA.S_mo_508589
