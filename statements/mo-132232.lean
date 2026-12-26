import Mathlib

/-!
MathOverflow 132232: Natural construction of Hodge (phi, Gamma)-modules.

In Berger's differential theory relating (phi, Gamma)-modules over the Robba
ring to (phi, N)-modules (and log-crystalline cohomology), the discrete
cyclotomic Gamma-action is differentiated to the operator
  N = (1 + T) * d/dT
on polynomials / power series in T, interacting with the cyclotomic Frobenius
  phi(T) = (1 + T)^p - 1
and the cyclotomic monoid action
  gamma_a(T) = (1 + T)^a - 1.

This file formalizes the exact differential commutation laws over any
commutative ring R:
  1. For all p, a in N, phi_p and gamma_a commute on R[T]:
     phi_p(gamma_a(f)) = gamma_a(phi_p(f)).
  2. The operator N = (1 + T) * d/dT is a K-linear derivation on R[T].
  3. The exact Frobenius-differential commutation law:
     N(phi_p(f)) = p * phi_p(N(f)) for all f in R[T].
  4. The exact Gamma-differential commutation law:
     N(gamma_a(f)) = a * gamma_a(N(f)) for all a in N, f in R[T].
  5. Tensor-product stability of the (phi, N)-module relation N o phi = p * phi o N:
     given two (phi, N)-modules (M_1, phi_1, N_1) and (M_2, phi_2, N_2), the
     induced Frobenius phi_1 x phi_2 and Leibniz operator N_1 x id + id x N_2
     satisfy the exact same commutation law N o phi = p * phi o N.

Scope note: formalizes the exact algebraic and differential (phi, Gamma, N)
identities on R[T] and on tensor products of (phi, N)-modules over an arbitrary
commutative ring R, rather than analytic convergence radii of the Robba ring.
-/

namespace OMA.S_mo_132232

/-- The cyclotomic endomorphism phi_m(T) = (1 + T)^m - 1 on R[T]. -/
noncomputable def cycloEnd (R : Type*) [CommRing R] (m : ℕ) :
    Polynomial R →ₐ[R] Polynomial R :=
  Polynomial.aeval ((1 + Polynomial.X) ^ m - 1)

/-- The differential operator N = (1 + T) * d/dT on R[T]. -/
noncomputable def diffOp (R : Type*) [CommRing R] (f : Polynomial R) : Polynomial R :=
  (1 + Polynomial.X) * Polynomial.derivative f

/-- Exact commutation, derivation, and (phi, N)-module tensor-product laws. -/
theorem main :
    ∀ (R : Type*) [CommRing R] (p a : ℕ),
      (∀ f : Polynomial R,
        cycloEnd R p (cycloEnd R a f) = cycloEnd R a (cycloEnd R p f)) ∧
      (∀ f g : Polynomial R,
        diffOp R (f * g) = diffOp R f * g + f * diffOp R g) ∧
      (∀ f : Polynomial R,
        diffOp R (cycloEnd R p f) = (p : Polynomial R) * cycloEnd R p (diffOp R f)) ∧
      (∀ f : Polynomial R,
        diffOp R (cycloEnd R a f) = (a : Polynomial R) * cycloEnd R a (diffOp R f)) ∧
      (∀ (M1 M2 : Type*) [AddCommGroup M1] [AddCommGroup M2]
        (φ1 : M1 →+ M1) (N1 : M1 →+ M1) (φ2 : M2 →+ M2) (N2 : M2 →+ M2),
        (∀ x : M1, N1 (φ1 x) = p • φ1 (N1 x)) →
        (∀ y : M2, N2 (φ2 y) = p • φ2 (N2 y)) →
        ∀ (x : M1) (y : M2),
          TensorProduct.tmul ℤ (N1 (φ1 x)) (φ2 y) + TensorProduct.tmul ℤ (φ1 x) (N2 (φ2 y)) =
          p • (TensorProduct.tmul ℤ (φ1 (N1 x)) (φ2 y) + TensorProduct.tmul ℤ (φ1 x) (φ2 (N2 y)))) := by
  sorry

end OMA.S_mo_132232
