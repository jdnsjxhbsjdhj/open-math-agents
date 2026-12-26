import Mathlib

/-!
# Reducible Representations: Quotient Action and Characteristic-Polynomial Factorization

Source: https://mathoverflow.net/questions/435869 (question body on the
Langlands correspondence for `GL_n` over global fields of positive
characteristic, contrasting cuspidal/irreducible and non-cuspidal/reducible
representations).

This statement formalizes two exact linear-algebraic pillars:
1. **Induced quotient representation and dimension split:** for any field `K`,
   finite-dimensional `K`-vector space `V`, group `G`, representation
   `ρ : G →* (V →ₗ[K] V)`, and proper nonzero `G`-invariant subspace `W ≤ V`
   (`W ≠ ⊥`, `W ≠ ⊤`), the action descends to a representation
   `ρ̄ : G →* ((V ⧸ W) →ₗ[K] (V ⧸ W))` with
   `Module.finrank K W + Module.finrank K (V ⧸ W) = Module.finrank K V`,
   `0 < Module.finrank K W`, and `Module.finrank K W < Module.finrank K V`.
2. **Block upper-triangular characteristic polynomial factorization:** over any
   commutative ring `R`, for any `p q : ℕ` and matrices
   `A : Matrix (Fin p) (Fin p) R`, `B : Matrix (Fin p) (Fin q) R`,
   `D : Matrix (Fin q) (Fin q) R`,
   `(Matrix.fromBlocks A B 0 D).charpoly = A.charpoly * D.charpoly`
   (matching the isobaric `L`-factorization `L(s, π₁ ⊞ π₂) = L(s, π₁) L(s, π₂)`).

What is not formalized: automorphic representations of `GL_n(𝔸_K)` or
Lafforgue's global Langlands bijection in positive characteristic.

Credit: @yhay81
-/

namespace OMA.S_mo_435869

theorem main : (∀ (K V G : Type) [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] [Group G] (ρ : G →* (V →ₗ[K] V)) (W : Submodule K V), (∀ g : G, ∀ w ∈ W, ρ g w ∈ W) → W ≠ ⊥ → W ≠ ⊤ → (∃ ρq : G →* ((V ⧸ W) →ₗ[K] (V ⧸ W)), ∀ (g : G) (v : V), ρq g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ρ g v)) ∧ Module.finrank K W + Module.finrank K (V ⧸ W) = Module.finrank K V ∧ 0 < Module.finrank K W ∧ Module.finrank K W < Module.finrank K V) ∧ (∀ (R : Type) [CommRing R] (p q : ℕ) (A : Matrix (Fin p) (Fin p) R) (B : Matrix (Fin p) (Fin q) R) (D : Matrix (Fin q) (Fin q) R), (Matrix.fromBlocks A B 0 D).charpoly = A.charpoly * D.charpoly) := by sorry

end OMA.S_mo_435869
