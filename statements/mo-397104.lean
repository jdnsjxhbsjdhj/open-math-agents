import Mathlib

/-!
# Alternating Dimension Sum of Finite Exact Sequences (Gersten/Bloch–Ogus Resolutions)

Source: https://mathoverflow.net/questions/397104 (question body on whether
Deligne and truncated algebraic de Rham cohomologies define Bloch–Ogus
cohomology theories, which are governed by exact Gersten/Cousin resolutions).

For any field `K`, length `n : ℕ`, finite-dimensional `K`-vector spaces
`V : Fin (n + 1) → Type`, and differentials `d : ∀ i : Fin n, V i.castSucc →ₗ[K] V i.succ`
forming an exact sequence `0 → V 0 → V 1 → ⋯ → V n → 0`
(`Function.Injective (d 0)`, `Function.Surjective (d ⟨n - 1, _⟩)`, and
`LinearMap.range (d i.castSucc) = LinearMap.ker (d i.succ)` at every interior
degree), this statement formalizes:
1. **Alternating dimension sum vanishes:**
   `∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val * (Module.finrank K (V i) : ℤ) = 0`.
2. **Kernel-image telescoping identity:** for every `k : Fin n`,
   `Module.finrank K (LinearMap.range (d k)) + Module.finrank K (LinearMap.ker (d k)) = Module.finrank K (V k.castSucc)`.

What is not formalized: Bloch–Ogus axioms (localization, homotopy invariance,
étale descent), algebraic Deligne cohomology, or truncated de Rham complexes.

Credit: @yhay81
-/

namespace OMA.S_mo_397104

theorem main : ∀ (K : Type) [Field K] (n : ℕ) (hn : 1 ≤ n) (V : Fin (n + 1) → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)] (d : ∀ i : Fin n, V i.castSucc →ₗ[K] V i.succ), Function.Injective (d ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩) → Function.Surjective (d ⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) Nat.zero_lt_one⟩) → (∀ i : ℕ, (hi : i + 1 < n) → LinearMap.range (d ⟨i, by omega⟩) = LinearMap.ker (d ⟨i + 1, hi⟩)) → (∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val * (Module.finrank K (V i) : ℤ)) = 0 ∧ (∀ k : Fin n, Module.finrank K (LinearMap.range (d k)) + Module.finrank K (LinearMap.ker (d k)) = Module.finrank K (V k.castSucc)) := by sorry

end OMA.S_mo_397104
