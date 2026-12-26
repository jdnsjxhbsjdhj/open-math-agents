import Mathlib

/-!
# Constancy of the Euler-Poincaré Characteristic on Smooth Open Loci

Source: https://mathoverflow.net/questions/351836 (question body and comment
noting that an open subset `U` of an irreducible component `H` is connected, so
a locally constant Euler-Poincaré characteristic `χ : U → ℤ` is constant).

This statement formalizes:
1. Any nonempty open subset `U` of an irreducible subset `H ⊆ X` is connected
   (specifically `IsPreconnected U` and `U.Nonempty`).
2. Any locally constant integer function `χ : U → ℤ` (such as the topological
   Euler-Poincaré characteristic in a smooth proper family via Ehresmann's lemma)
   is constant on `U`.
3. For any finite cochain complex `0 → C^0 → ⋯ → C^d → 0` of finite-dimensional
   `K`-vector spaces with `d_i ∘ d_{i-1} = 0`, the alternating sum of
   `finrank C^i` equals the alternating sum of cohomology dimensions
   `finrank (ker d_i ⧸ im d_{i-1})`.

What is not formalized: Hilbert schemes of surfaces in `ℙ^n_ℂ` or Ehresmann's
fibration theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_351836

theorem main : (∀ (X : Type) [TopologicalSpace X] (H U : Set X), IsIrreducible H → U ⊆ H → U.Nonempty → IsOpen ((Subtype.val : H → X) ⁻¹' U) → IsConnected U ∧ ∀ (χ : U → ℤ), IsLocallyConstant χ → ∀ (x y : U), χ x = χ y) ∧ (∀ (K : Type) [Field K] (d : ℕ) (C : Fin (d + 1) → Type) [∀ i, AddCommGroup (C i)] [∀ i, Module K (C i)] [∀ i, Module.Finite K (C i)] (δ : ∀ i : Fin d, C i.castSucc →ₗ[K] C i.succ), (∀ (i : ℕ) (hi : i + 1 < d), (δ ⟨i + 1, hi⟩).comp (δ ⟨i, by omega⟩) = 0) → (∑ i : Fin (d + 1), (-1 : ℤ) ^ i.val * (Module.finrank K (C i) : ℤ)) = ∑ i : Fin (d + 1), (-1 : ℤ) ^ i.val * (((if hi : i.val < d then Module.finrank K (LinearMap.ker (δ ⟨i.val, hi⟩)) else Module.finrank K (C i)) : ℤ) - ((if hi0 : 0 < i.val then Module.finrank K (LinearMap.range (δ ⟨i.val - 1, by omega⟩)) else 0) : ℤ))) := by sorry

end OMA.S_mo_351836
