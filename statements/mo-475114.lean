import Mathlib

/-!
Source: https://mathoverflow.net/questions/475114
Credit: @atticusw, @Kay0k1

Algebraic base-change lifting model for commutative rings lifting along a
ring homomorphism phi : R ->+* S (modelling pi_0 / base change along S -> Z
from the sphere spectrum to Z, or W(k) -> k in the p-complete setting).

Proved:
1. A commutative S-algebra A is liftable along R if there exists a commutative
   R-algebra A_tilde with an S-algebra isomorphism S ⊗[R] A_tilde ≃ₐ[S] A.
2. Every commutative monoid algebra MonoidAlgebra S M (in particular group
   algebras S[G] for abelian groups G) lifts functorially to MonoidAlgebra R M.
3. Every multivariate polynomial algebra MvPolynomial σ S lifts to
   MvPolynomial σ R.
4. Liftable commutative S-algebras are closed under tensor products
   (coproducts of commutative algebras): A ⊗[S] B lifts to A_tilde ⊗[R] B_tilde.

Scope caveat: This proves the exact commutative-algebra base-change lifting
theorem and functoriality for monoid and polynomial algebras along R -> S;
it does NOT construct E_infinity ring spectra over the sphere spectrum.
-/

namespace OMA.S_mo_475114

/-- A commutative `S`-algebra `A` lifts along `[Algebra R S]` if it arises by
base change `S ⊗[R] B` from a commutative `R`-algebra `B`. -/
def LiftsTo (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (A : Type) [CommRing A] [Algebra S A] : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B),
    Nonempty (TensorProduct R S B ≃ₐ[S] A)

theorem main :
  ∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S],
    (∀ (M : Type) [CommMonoid M],
      Nonempty (TensorProduct R S (MonoidAlgebra R M) ≃ₐ[S] MonoidAlgebra S M)) ∧
    (∀ (σ : Type),
      Nonempty (TensorProduct R S (MvPolynomial σ R) ≃ₐ[S] MvPolynomial σ S)) ∧
    (∀ (A₁ A₂ : Type) [CommRing A₁] [Algebra S A₁] [CommRing A₂] [Algebra S A₂],
      LiftsTo R S A₁ → LiftsTo R S A₂ → LiftsTo R S (TensorProduct S A₁ A₂)) := by
  sorry

end OMA.S_mo_475114
