import Mathlib

/-!
# Obstruction theory for co-A-infinity structures

Source: https://mathoverflow.net/questions/50503

The post asks for the deformation theory of co-A-infinity structures: for A-infinity structures the tower of
A_n-structures has k-invariants whose shape is that of the Hochschild differential, and one wants the
corresponding obstruction groups and differential on the co-A-infinity side.

The theorem is the algebraic version of this obstruction theory. V is a module over a commutative ring with an
involution ε recording the parity (the desuspended reduced chains), and T is its tensor algebra. A
co-A-infinity structure is a family of odd derivations D_k of T, where D_k comes from a map from V to the
k-th tensor power of V, such that the sum D of the D_k satisfies D^2 = 0. A co-A_n structure is the
truncation of this: the components of D^2 of length at most n vanish. Here D_1 is the internal
differential, D_2 the comultiplication and D_3 the coassociating homotopy.

The theorem states the following.
* An odd derivation D_k is the same as a parity reversing map from V to the k-th tensor power.
* For a co-A_{n-1} structure with n ≥ 3 the obstruction, the sum of D_i D_j over i + j = n + 1 with
  i, j ≥ 2, is an even derivation given by a map from V to the n-th tensor power, and it is a cocycle for the
  commutator with D_1.
* A co-A_n structure extending the given one exists if and only if this cocycle is a coboundary, and the
  extensions form a torsor under the odd cocycles of length n.
* Changing D_{n-1} by a cocycle C (n ≥ 4) changes the obstruction by D_2 C + C D_2. This is the first
  differential of the tower; on V it is the co-Hochschild differential of the comultiplication D_2.
* If D_1 = 0 and n ≥ 4, so that D_2 is coassociative, this differential has square zero.
-/

namespace OMA.S_mo_50503

open TensorAlgebra Finset

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

/-- The sign automorphism of the tensor algebra induced by the parity involution of V. -/
noncomputable def sgn (ε : V →ₗ[R] V) : TensorAlgebra R V →ₐ[R] TensorAlgebra R V :=
  TensorAlgebra.lift R ((TensorAlgebra.ι R).comp ε)

/-- The k-th tensor power of V inside the tensor algebra. -/
def len (R V : Type) [CommRing R] [AddCommGroup V] [Module R V] (k : ℕ) :
    Submodule R (TensorAlgebra R V) :=
  LinearMap.range (TensorAlgebra.ι R : V →ₗ[R] TensorAlgebra R V) ^ k

/-- D is an odd derivation of the tensor algebra whose restriction to V has values in length k. -/
def IsOddDer (ε : V →ₗ[R] V) (k : ℕ) (D : Module.End R (TensorAlgebra R V)) : Prop :=
  (∀ a b, D (a * b) = D a * b + sgn ε a * D b) ∧ (∀ a, sgn ε (D a) = - D (sgn ε a)) ∧
    ∀ v, D (ι R v) ∈ len R V k

/-- P is an even derivation of the tensor algebra whose restriction to V has values in length k. -/
def IsEvenDer (ε : V →ₗ[R] V) (k : ℕ) (P : Module.End R (TensorAlgebra R V)) : Prop :=
  (∀ a b, P (a * b) = P a * b + a * P b) ∧ (∀ a, sgn ε (P a) = P (sgn ε a)) ∧
    ∀ v, P (ι R v) ∈ len R V k

/-- The operators D_1, ..., D_n form a co-A_n structure: the component of D^2 that raises the length
by N - 1 vanishes for N = 1, ..., n. The value of D at 0 is 0, and values above n are ignored. -/
def IsCoA (ε : V →ₗ[R] V) (n : ℕ) (D : ℕ → Module.End R (TensorAlgebra R V)) : Prop :=
  D 0 = 0 ∧ (∀ k, 1 ≤ k → k ≤ n → IsOddDer ε k (D k)) ∧
    ∀ N, 1 ≤ N → N ≤ n → ∑ p ∈ antidiagonal (N + 1), D p.1 * D p.2 = 0

/-- The obstruction to finding D_n, in terms of D_2, ..., D_{n-1}. -/
def obstruction (D : ℕ → Module.End R (TensorAlgebra R V)) (n : ℕ) : Module.End R (TensorAlgebra R V) :=
  ∑ p ∈ (antidiagonal (n + 1)).filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2), D p.1 * D p.2

theorem main : ∀ (R V : Type) [CommRing R] [AddCommGroup V] [Module R V] (ε : V →ₗ[R] V),
    ε.comp ε = LinearMap.id →
    (∀ (k : ℕ) (f : V →ₗ[R] TensorAlgebra R V), (∀ v, f v ∈ len R V k) →
      (∀ v, sgn ε (f v) = - f (ε v)) → ∃! D, IsOddDer ε k D ∧ ∀ v, D (ι R v) = f v) ∧
    (∀ (n : ℕ) (D : ℕ → Module.End R (TensorAlgebra R V)), 3 ≤ n → IsCoA ε (n - 1) D →
      IsEvenDer ε n (obstruction D n) ∧
      D 1 * obstruction D n = obstruction D n * D 1 ∧
      ((∃ E, IsCoA ε n (Function.update D n E)) ↔
        ∃ E, IsOddDer ε n E ∧ obstruction D n = - (D 1 * E + E * D 1)) ∧
      (∀ E E', IsCoA ε n (Function.update D n E) →
        (IsCoA ε n (Function.update D n E') ↔
          IsOddDer ε n (E' - E) ∧ D 1 * (E' - E) + (E' - E) * D 1 = 0)) ∧
      (4 ≤ n → ∀ C, IsOddDer ε (n - 1) C → D 1 * C + C * D 1 = 0 →
        IsCoA ε (n - 1) (Function.update D (n - 1) (D (n - 1) + C)) ∧
        obstruction (Function.update D (n - 1) (D (n - 1) + C)) n =
          obstruction D n + (D 2 * C + C * D 2)) ∧
      (4 ≤ n → D 1 = 0 → ∀ C, D 2 * (D 2 * C + C * D 2) - (D 2 * C + C * D 2) * D 2 = 0)) := by
  sorry

end OMA.S_mo_50503
