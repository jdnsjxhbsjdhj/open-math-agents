import Mathlib

/-!
# An increasing generating sequence of factors N_k isomorphic to N, with N = N_k ⊗ N_k'

Source: https://mathoverflow.net/questions/408462

In the last step of Connes' proof that injectivity implies hyperfiniteness one starts from a
McDuff factor, N isomorphic to N ⊗ R, and chooses an increasing generating sequence of subfactors
N_k, each isomorphic to N, each with relative commutant isomorphic to R, and with N = N_k ⊗ N_k'.
The question is where this sequence comes from.

The theorem constructs the sequence in the algebraic setting, that is, for algebras over a field
and algebraic tensor products. The role of a factor is played by an algebra with trivial center,
and the role of R by the infinite tensor power of the 2 x 2 matrices: an algebra R with an
isomorphism of M_2 ⊗ R with R such that the finite tensor powers of M_2, embedded through it,
exhaust R. Existence of such an R is part of the statement.
-/

namespace OMA.S_mo_408462

open scoped TensorProduct

/-- The algebra of `2 × 2` matrices. -/
abbrev M (K : Type) [Field K] := Matrix (Fin 2) (Fin 2) K

/-- The images in `R` of the finite tensor powers of `M_2`: the first one is `K`, and the next one
is the image of `M_2 ⊗ (previous one)`. -/
noncomputable def finitePower {K R : Type} [Field K] [Ring R] [Algebra K R]
    (φ : M K ⊗[K] R ≃ₐ[K] R) : ℕ → Subalgebra K R
  | 0 => ⊥
  | k + 1 => (φ.toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id K (M K)) (finitePower φ k).val)).range

/-- `R` is the infinite tensor power of `M_2`: it is the union of the finite tensor powers. -/
def IsInfinitePower {K R : Type} [Field K] [Ring R] [Algebra K R]
    (φ : M K ⊗[K] R ≃ₐ[K] R) : Prop :=
  ∀ x : R, ∃ k, x ∈ finitePower φ k

theorem main : ∀ (K : Type) [Field K],
    (∃ (R : Type) (_ : Ring R) (_ : Algebra K R) (φ : M K ⊗[K] R ≃ₐ[K] R),
      Nontrivial R ∧ IsInfinitePower φ) ∧
    ∀ (R : Type) [Ring R] [Algebra K R] (φ : M K ⊗[K] R ≃ₐ[K] R), IsInfinitePower φ →
      ∀ (N : Type) [Ring N] [Nontrivial N] [Algebra K N], Subalgebra.center K N = ⊥ →
        ∀ _ : N ≃ₐ[K] N ⊗[K] R,
          ∃ S : ℕ → Subalgebra K N, Monotone S ∧ (∀ x : N, ∃ k, x ∈ S k) ∧
            ∀ k, Nonempty (S k ≃ₐ[K] N) ∧
              Nonempty (Subalgebra.centralizer K (S k : Set N) ≃ₐ[K] R) ∧
              Function.Bijective (Submodule.mulMap (Subalgebra.toSubmodule (S k))
                (Subalgebra.toSubmodule (Subalgebra.centralizer K (S k : Set N)))) := by
  sorry

end OMA.S_mo_408462
