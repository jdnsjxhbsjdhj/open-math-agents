import Mathlib

/-!
# Ideals of the maximal tensor product of C*-algebras

Source: https://mathoverflow.net/questions/365698
Credit: @Kay0k1

The question asks what is known about ideals of the maximal tensor product of two C*-algebras.
Main proves two basic general facts, for arbitrary (possibly non-unital) C*-algebras A and B.

The maximal tensor product is described by its universal property: a C*-algebra D with a
*-homomorphism from the algebraic tensor product of A and B with dense range, through which every
*-homomorphism from the algebraic tensor product to a C*-algebra factors.

1. Product ideals and exactness. Let f : A -> A' and g : B -> B' be surjective *-homomorphisms with
kernels I and J, so A' = A/I and B' = B/J. There is a unique *-homomorphism from the maximal tensor
product of A and B to that of A' and B' induced by f and g. It is surjective and its kernel is
exactly the closed linear span of the elementary tensors a (x) b with a in I or b in J.
2. Prime ideals. Every closed prime ideal P of the maximal tensor product determines a prime ideal
of A, consisting of all a with a (x) b in P for every b, and in the same way a prime ideal of B.

Scope: the existence of D is a standard fact that is not proved here. Nothing is claimed about
ideals that are not product ideals beyond part 2; as the question notes, they exist in general.
-/

namespace OMA.S_mo_365698

open TensorProduct

/-- D together with ι is a maximal tensor product of the C*-algebras A and B. -/
structure IsMaxTensor {A B D : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra D] (ι : (A ⊗[ℂ] B) →⋆ₙₐ[ℂ] D) : Prop where
  dense : DenseRange ι
  lift : ∀ (E : Type) [NonUnitalCStarAlgebra E] (σ : (A ⊗[ℂ] B) →⋆ₙₐ[ℂ] E),
    ∃ φ : D →⋆ₙₐ[ℂ] E, ∀ z, φ (ι z) = σ z

/-- The closed linear span in D of the elementary tensors a ⊗ b with a in the kernel of f or b in
the kernel of g. -/
def productIdeal {A B A' B' D : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra B'] [NonUnitalCStarAlgebra D]
    (ι : (A ⊗[ℂ] B) →⋆ₙₐ[ℂ] D) (f : A →⋆ₙₐ[ℂ] A') (g : B →⋆ₙₐ[ℂ] B') : Submodule ℂ D :=
  (Submodule.span ℂ {x : D | ∃ a b, (f a = 0 ∨ g b = 0) ∧ x = ι (a ⊗ₜ[ℂ] b)}).topologicalClosure

/-- P is a proper two-sided prime ideal. -/
structure IsPrimeIdeal {A : Type} [NonUnitalCStarAlgebra A] (P : Submodule ℂ A) : Prop where
  mul_left : ∀ a x, x ∈ P → a * x ∈ P
  mul_right : ∀ a x, x ∈ P → x * a ∈ P
  ne_top : P ≠ ⊤
  prime : ∀ x y, (∀ d, x * d * y ∈ P) → x ∈ P ∨ y ∈ P

/-- All a in A with a ⊗ b in P for every b in B. -/
def leftIdeal {A B D : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra D] (ι : (A ⊗[ℂ] B) →⋆ₙₐ[ℂ] D) (P : Submodule ℂ D) : Submodule ℂ A where
  carrier := {a | ∀ b, ι (a ⊗ₜ[ℂ] b) ∈ P}
  add_mem' h h' b := by
    rw [TensorProduct.add_tmul, map_add]
    exact P.add_mem (h b) (h' b)
  zero_mem' b := by
    rw [TensorProduct.zero_tmul, map_zero]
    exact P.zero_mem
  smul_mem' c a h b := by
    rw [← TensorProduct.smul_tmul', map_smul]
    exact P.smul_mem c (h b)

/-- All b in B with a ⊗ b in P for every a in A. -/
def rightIdeal {A B D : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra D] (ι : (A ⊗[ℂ] B) →⋆ₙₐ[ℂ] D) (P : Submodule ℂ D) : Submodule ℂ B where
  carrier := {b | ∀ a, ι (a ⊗ₜ[ℂ] b) ∈ P}
  add_mem' h h' a := by
    rw [TensorProduct.tmul_add, map_add]
    exact P.add_mem (h a) (h' a)
  zero_mem' a := by
    rw [TensorProduct.tmul_zero, map_zero]
    exact P.zero_mem
  smul_mem' c b h a := by
    rw [TensorProduct.tmul_smul, map_smul]
    exact P.smul_mem c (h a)

theorem main :
    (∀ (A B A' B' D D' : Type) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
      [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra B'] [NonUnitalCStarAlgebra D]
      [NonUnitalCStarAlgebra D'] (ι : (A ⊗[ℂ] B) →⋆ₙₐ[ℂ] D) (ι' : (A' ⊗[ℂ] B') →⋆ₙₐ[ℂ] D')
      (f : A →⋆ₙₐ[ℂ] A') (g : B →⋆ₙₐ[ℂ] B'),
      IsMaxTensor ι → IsMaxTensor ι' → Function.Surjective f → Function.Surjective g →
      ∃ π : D →⋆ₙₐ[ℂ] D', (∀ a b, π (ι (a ⊗ₜ[ℂ] b)) = ι' (f a ⊗ₜ[ℂ] g b)) ∧
        (∀ π' : D →⋆ₙₐ[ℂ] D', (∀ a b, π' (ι (a ⊗ₜ[ℂ] b)) = ι' (f a ⊗ₜ[ℂ] g b)) → π' = π) ∧
        Function.Surjective π ∧ ∀ x, π x = 0 ↔ x ∈ productIdeal ι f g) ∧
    (∀ (A B D : Type) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
      [NonUnitalCStarAlgebra D] (ι : (A ⊗[ℂ] B) →⋆ₙₐ[ℂ] D), IsMaxTensor ι →
      ∀ P : Submodule ℂ D, IsClosed (P : Set D) → IsPrimeIdeal P →
        IsPrimeIdeal (leftIdeal ι P) ∧ IsPrimeIdeal (rightIdeal ι P)) := by
  sorry

end OMA.S_mo_365698
