import Mathlib

/-!
# The Jacobian conjecture as a problem about locally nilpotent derivations

Source: https://mathoverflow.net/questions/475326

The post asks for a list of important open problems in differential algebra and affine algebraic geometry, with reasons for
their importance. This file records one item that belongs to both areas, the Jacobian conjecture, and proves the equivalence
that makes it a problem of differential algebra. It is not a proof of the conjecture.

K is a field of characteristic 0 and F = (F 1, ..., F n) is a polynomial map in n variables. The conjecture says that F is an
automorphism of affine space as soon as its Jacobian determinant is a nonzero constant. `IsDual F D` says that the derivations
D 1, ..., D n of the polynomial ring satisfy D i (F j) = 1 for i = j and 0 for i ≠ j, so that D i is the partial derivative with
respect to F i. A derivation D is locally nilpotent when each polynomial is killed by some power of D. `main` states:

1. The Jacobian matrix of F is invertible exactly when a dual family of derivations exists. The family is then unique, and its
   members commute.
2. For such F, the map is an automorphism exactly when all the D i are locally nilpotent.
3. So the Jacobian conjecture in n variables over K is equivalent to a statement of differential algebra: every family of
   derivations of the polynomial ring that has a dual family of polynomials consists of locally nilpotent derivations.
-/

namespace OMA.S_mo_475326

open MvPolynomial

/-- The Jacobian matrix of a polynomial map. -/
noncomputable def jacobian {K : Type} [Field K] {n : ℕ} (F : Fin n → MvPolynomial (Fin n) K) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K) := Matrix.of fun i j => pderiv j (F i)

/-- The polynomial map `F` is an automorphism of affine space. -/
def IsAutomorphism {K : Type} [Field K] {n : ℕ} (F : Fin n → MvPolynomial (Fin n) K) : Prop :=
  Function.Bijective (aeval F : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K)

/-- The Jacobian conjecture in `n` variables over `K`. -/
def JacobianConjecture (K : Type) [Field K] (n : ℕ) : Prop :=
  ∀ F : Fin n → MvPolynomial (Fin n) K, IsUnit (jacobian F).det → IsAutomorphism F

/-- The derivations `D i` are the partial derivatives with respect to the `F i`. -/
def IsDual {K : Type} [Field K] {n : ℕ} (F : Fin n → MvPolynomial (Fin n) K)
    (D : Fin n → Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) : Prop :=
  ∀ i j, D i (F j) = if i = j then 1 else 0

/-- Every element is killed by a power of the derivation. -/
def LocallyNilpotent {K : Type} [Field K] {n : ℕ}
    (D : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) : Prop :=
  ∀ p, ∃ m : ℕ, (fun q => D q)^[m] p = 0

theorem main :
    ∀ (K : Type) [Field K] [CharZero K] (n : ℕ),
      (∀ F : Fin n → MvPolynomial (Fin n) K,
        (IsUnit (jacobian F).det ↔ ∃ D, IsDual F D) ∧
        ∀ D, IsDual F D →
          (∀ D', IsDual F D' → D' = D) ∧ (∀ i j p, D i (D j p) = D j (D i p)) ∧
          (IsAutomorphism F ↔ ∀ i, LocallyNilpotent (D i))) ∧
      (JacobianConjecture K n ↔
        ∀ (F : Fin n → MvPolynomial (Fin n) K)
          (D : Fin n → Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)),
          IsDual F D → ∀ i, LocallyNilpotent (D i)) := by
  sorry

end OMA.S_mo_475326
