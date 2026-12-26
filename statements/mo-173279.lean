import Mathlib

/-!
# Beauville Proposition 6: `S_r`-Invariants for `H²(S^{[r]}) ≃ H²(S) ⊕ K[E]`

Source: https://mathoverflow.net/questions/173279 (question body recalling
Beauville's Proposition 6 computing `H²(S_*^{[r]}, ℂ)` as the `S_r`-invariant
part of `(⊕_i pr_i^* H²(S, ℂ)) ⊕ (⊕_{i > j} ℂ E_{ij})`).

For any field `K`, integer `r ≥ 2`, and `K`-vector space `H`, let
`P := {p : Fin r × Fin r // p.2 < p.1}` index the `r(r - 1) / 2` pairwise
diagonals `E_{ij}` (`i > j`). Define the `Equiv.Perm (Fin r)`-action on
`(Fin r → H) × (P → K)` permuting coordinates on `Fin r → H` and unordered
pairs on `P → K`. Then:
1. The `S_r`-invariant subspace `invSub` consists precisely of pairs `(f, c)`
   where both `f` and `c` are constant functions.
2. There is a `K`-linear isomorphism `invSub ≃ₗ[K] H × K`.
3. When `Module.Finite K H`, `Module.finrank K invSub = Module.finrank K H + 1`
   (in particular `b₂(S) = 22` gives `b₂(S^{[r]}) = 23` for all `r ≥ 2`).

What is not formalized: Hilbert schemes of points on K3 surfaces, the
Hilbert–Chow morphism, or extending `H²` from `S_*^{[r]}` to `S^{[r]}`.

Credit: @yhay81
-/

namespace OMA.S_mo_173279

theorem main : ∀ (K H : Type) [Field K] [AddCommGroup H] [Module K H] (r : ℕ), 2 ≤ r → let P := {p : Fin r × Fin r // p.2 < p.1}; let actP : Equiv.Perm (Fin r) → P → P := fun σ p ↦ ⟨(max (σ p.1.1) (σ p.1.2), min (σ p.1.1) (σ p.1.2)), min_lt_max.mpr (σ.injective.ne (ne_of_gt p.2))⟩; let invSub : Submodule K ((Fin r → H) × (P → K)) := { carrier := {x | ∀ σ : Equiv.Perm (Fin r), (fun i ↦ x.1 (σ i)) = x.1 ∧ (fun p ↦ x.2 (actP σ p)) = x.2}, add_mem' := fun hx hy σ ↦ ⟨by ext i; exact congrArg₂ (· + ·) (congrFun (hx σ).1 i) (congrFun (hy σ).1 i), by ext p; exact congrArg₂ (· + ·) (congrFun (hx σ).2 p) (congrFun (hy σ).2 p)⟩, zero_mem' := fun _ ↦ ⟨rfl, rfl⟩, smul_mem' := fun a _ hx σ ↦ ⟨by ext i; exact congrArg (a • ·) (congrFun (hx σ).1 i), by ext p; exact congrArg (a • ·) (congrFun (hx σ).2 p)⟩ }; (∀ x : (Fin r → H) × (P → K), x ∈ invSub ↔ (∀ i j : Fin r, x.1 i = x.1 j) ∧ (∀ p q : P, x.2 p = x.2 q)) ∧ Nonempty (invSub ≃ₗ[K] H × K) ∧ (Module.Finite K H → Module.finrank K invSub = Module.finrank K H + 1) := by sorry

end OMA.S_mo_173279
