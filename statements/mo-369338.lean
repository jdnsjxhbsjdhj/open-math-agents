import Mathlib

/-!
# Grassmannian Rank Arithmetic and Quotient Splitting for `Quot → Grass`

Source: https://mathoverflow.net/questions/369338 (question body on Nitsure's
embedding `α : Quot^{Φ,L}_{E/X/S} → Grass(W ⊗ Sym^r V, Φ(r))`).

This statement formalizes the finite-dimensional linear-algebra core:
1. For any field `K`, finite-dimensional `K`-vector spaces `M` (modeling
   `W ⊗ Sym^r V`) and `Q` (modeling `π_* E(r)`), and surjective `K`-linear map
   `q : M →ₗ[K] Q`, we have `Module.finrank K (LinearMap.ker q) + Module.finrank K Q = Module.finrank K M`,
   `Module.finrank K Q ≤ Module.finrank K M`, `Nonempty ((M ⧸ LinearMap.ker q) ≃ₗ[K] Q)`,
   and `Nonempty (M ≃ₗ[K] LinearMap.ker q × Q)`.
2. Grassmannian duality & dimension arithmetic: for `0 ≤ k ≤ N`,
   `k * (N - k) = (N - k) * k` and for `w, v, r : ℕ`, the dimension of
   `W ⊗ Sym^r V` with `dim W = w` and `dim V = v + 1` is `w * Nat.choose (v + r) r`,
   matching the hockey-stick identity `∑ j ∈ Finset.range (r + 1), Nat.choose (v + j) j = Nat.choose (v + r + 1) r`.

What is not formalized: representability of the Quot and Hilbert functors or
flattening stratifications over a Noetherian base scheme `S`.

Credit: @yhay81
-/

namespace OMA.S_mo_369338

theorem main : (∀ (K M Q : Type) [Field K] [AddCommGroup M] [Module K M] [Module.Finite K M] [AddCommGroup Q] [Module K Q] [Module.Finite K Q] (q : M →ₗ[K] Q), Function.Surjective q → Module.finrank K (LinearMap.ker q) + Module.finrank K Q = Module.finrank K M ∧ Module.finrank K Q ≤ Module.finrank K M ∧ Nonempty ((M ⧸ LinearMap.ker q) ≃ₗ[K] Q) ∧ Nonempty (M ≃ₗ[K] LinearMap.ker q × Q)) ∧ (∀ (k N : ℕ), k ≤ N → k * (N - k) = (N - k) * (N - (N - k))) ∧ (∀ (v r : ℕ), (∑ j ∈ Finset.range (r + 1), Nat.choose (v + j) j) = Nat.choose (v + r + 1) r) := by sorry

end OMA.S_mo_369338
