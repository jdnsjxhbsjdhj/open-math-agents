import Mathlib

/-!
# Links between modules and the finite slope parts: the algebra behind gluing an eigenvariety

Source: https://mathoverflow.net/questions/258910

The post compares two constructions of eigenvarieties. In the one of Buzzard the modules M_X over affinoids X of the
weight space are related by links. In the one of Hansen the datum is a coherent sheaf on the spectral variety, and links
are not mentioned. The post asks why links are not needed there, and what the spreading out of a module is.

A primitive link between modules M and N with operators U_M and U_N is a map α from M to N with a map c from N to M
such that U_M = c α and U_N = α c. `main` states the algebraic facts for which links are used, for modules over any
commutative ring, without topology:
1. For every polynomial Q with invertible constant term, α restricts to an isomorphism from the kernel of Q(U_M) to the
   kernel of Q(U_N), and its inverse is c followed by the inverse of U_M. These kernels are the finite slope parts
   that are the local sections of the coherent sheaf.
2. For finite free modules the two characteristic power series agree: det(1 - X C A) = det(1 - X A C).
3. If Q = Q1 Q2 with Q1 and Q2 coprime, then the kernel of Q(U) is the direct sum of the kernels of Q1(U) and Q2(U),
   which is the compatibility needed to glue the local sections over the pieces of the spectral variety.
-/

namespace OMA.S_mo_258910

theorem main :
    (∀ (R : Type) [CommRing R] (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
      (α : M →ₗ[R] N) (c : N →ₗ[R] M) (Q : Polynomial R), IsUnit (Q.coeff 0) →
      ∃ e : LinearMap.ker (Polynomial.aeval (c ∘ₗ α) Q) ≃ₗ[R] LinearMap.ker (Polynomial.aeval (α ∘ₗ c) Q),
        (∀ x, (e x : N) = α x) ∧ (∀ y, (c ∘ₗ α) (e.symm y : M) = c y)) ∧
    (∀ (R : Type) [CommRing R] (m n : ℕ) (A : Matrix (Fin n) (Fin m) R) (B : Matrix (Fin m) (Fin n) R),
      (1 - (Polynomial.X : Polynomial R) • (B * A).map Polynomial.C).det =
        (1 - (Polynomial.X : Polynomial R) • (A * B).map Polynomial.C).det) ∧
    (∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] (U : M →ₗ[R] M)
      (Q1 Q2 : Polynomial R), IsCoprime Q1 Q2 →
      LinearMap.ker (Polynomial.aeval U Q1) ⊔ LinearMap.ker (Polynomial.aeval U Q2) =
        LinearMap.ker (Polynomial.aeval U (Q1 * Q2)) ∧
      Disjoint (LinearMap.ker (Polynomial.aeval U Q1)) (LinearMap.ker (Polynomial.aeval U Q2))) := by
  sorry

end OMA.S_mo_258910
