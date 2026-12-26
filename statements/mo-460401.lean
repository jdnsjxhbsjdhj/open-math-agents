import Mathlib

/-!
# Hodge–Tate Grading, Tate Twists, and Galois Invariants (Scholze Theorem 7.11)

Source: https://mathoverflow.net/questions/460401 (question body reproducing
Theorem 7.11 of Scholze's *p-adic Hodge Theory for Rigid-Analytic Varieties*:
`H^i(X_{k̄}, gr^0 𝕄) ≅ ⨁_j H^{i-j, j}(X, ℰ) ⊗_k k̂̄(-j)`).

This statement formalizes:
1. Degree-twist indexing: for `0 ≤ j ≤ i`, `(i - j) + j = i`, at `j = 0` we get
   `H^{i, 0}` with twist `0`, and at `j = i` we get `H^{0, i}` with twist `-i`.
2. Tate-twist Galois-invariant recovery: given a group `G`, a field `K`, a
   character `χ : G →* Kˣ`, a finite family of `K`-vector spaces `W : Fin (m + 1) → Type`,
   and the twisted diagonal `G`-action `(g • v) j := ((χ g ^ (-(j.val : ℤ)) : Kˣ) : K) • v j`
   on `∀ j, W j`, whenever for every `j : Fin (m + 1)` with `j.val ≠ 0` there
   exists `g : G` with `((χ g ^ (-(j.val : ℤ)) : Kˣ) : K) ≠ 1` (the algebraic
   analog of Tate's `H^0(G_k, ℂ_p(-j)) = 0` for `j ≠ 0`), the `G`-invariant
   subspace is `K`-linearly isomorphic to `W 0` (`H^{i, 0}`).

What is not formalized: proper smooth adic spaces, `𝔹_dR^+`-local systems, or
Tate's theorem `H^0(G_k, k̂̄(-j)) = 0` for `j ≠ 0`.

Credit: @yhay81
-/

namespace OMA.S_mo_460401

theorem main : (∀ i j : ℕ, j ≤ i → (i - j) + j = i ∧ (j = 0 → i - j = i ∧ -(j : ℤ) = 0) ∧ (j = i → i - j = 0 ∧ -(j : ℤ) = -(i : ℤ))) ∧ (∀ (K G : Type) [Field K] [Group G] (χ : G →* Kˣ) (m : ℕ) (W : Fin (m + 1) → Type) [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)], (∀ j : Fin (m + 1), j.val ≠ 0 → ∃ g : G, (((χ g) ^ (-(j.val : ℤ)) : Kˣ) : K) ≠ 1) → let invSub : Submodule K (∀ j : Fin (m + 1), W j) := { carrier := {v | ∀ (g : G) (j : Fin (m + 1)), (((χ g) ^ (-(j.val : ℤ)) : Kˣ) : K) • v j = v j}, add_mem' := fun hx hy g j ↦ by simp only [Pi.add_apply, smul_add, hx g j, hy g j], zero_mem' := fun g j ↦ by simp, smul_mem' := fun r _ hx g j ↦ by simp only [Pi.smul_apply, smul_comm _ r, hx g j] }; Nonempty (invSub ≃ₗ[K] W 0)) := by sorry

end OMA.S_mo_460401
