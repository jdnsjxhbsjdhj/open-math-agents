/-
Torsion bounds in Betti cohomology: determinant annihilation and Hadamard/Leibniz bound

Source: https://mathoverflow.net/questions/477045
Given a smooth projective variety X ⊂ P^N_C of dimension n and degree D, the
question asks for an explicit upper bound on the torsion in the Betti cohomology
groups H^i(X, ℤ) in terms of D and N (such as exp(D^N)).

We formalize the exact lattice-theoretic torsion-exponent bound for any
cellular/simplicial boundary matrix A ∈ M_n(ℤ) with det(A) ≠ 0:
1. Determinant annihilation (adjugate identity):
   For ANY integer matrix A ∈ M_n(ℤ), the determinant |det(A)| annihilates
   the entire cokernel ℤ^n / im(A) (via A * adjugate(A) = det(A) * I_n!).
   Consequently, whenever det(A) ≠ 0:
   - EVERY element x ∈ ℤ^n / im(A) is torsion, killed by |det(A)| >= 1;
   - The order of every element x divides |det(A)|, hence is bounded by |det(A)|!
2. Explicit Leibniz-factorial and exponential-type bounds:
   If every entry of A satisfies |A i j| <= M (M : ℕ), then:
   - |A.det| <= n! * M^n;
   - since n! <= n^n, |A.det| <= (n * M)^n!
   - Combining (1) and (2): every element of ℤ^n / im(A) has additive order
     at most n! * M^n <= (n * M)^n!
3. Exact sharpness in rank 1 (A = [[d]], d >= 1):
   ℤ / im([[d]]) ≃ₗ[ℤ] ZMod d has exact cardinality d = |det(A)|, and the
   generator has exact additive order d = |det(A)|!

Not formalized: bounding the minimal triangulation size and boundary-matrix
entries of a degree-D projective variety X ⊂ P^N_C via Chow varieties.

Conventions: Integer matrices via Matrix (Fin n) (Fin n) ℤ; cokernels via
QuotientAddGroup / Submodule; orders via addOrderOf.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_477045

/-- Cokernel ℤ^n / im(A) of an n×n integer matrix A. -/
abbrev matCoker {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Type :=
  (Fin n → ℤ) ⧸ LinearMap.range A.mulVecLin

theorem main : (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (x : matCoker A), A.det • x = 0 ∧ A.det.natAbs • x = 0) ∧ (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (x : matCoker A), A.det ≠ 0 → 0 < addOrderOf x ∧ addOrderOf x ∣ A.det.natAbs ∧ addOrderOf x ≤ A.det.natAbs) ∧ (∀ (n M : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), (∀ i j : Fin n, (A i j).natAbs ≤ M) → A.det.natAbs ≤ Nat.factorial n * M ^ n ∧ A.det.natAbs ≤ (n * M) ^ n) ∧ (∀ (n M : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), A.det ≠ 0 → (∀ i j : Fin n, (A i j).natAbs ≤ M) → ∀ x : matCoker A, addOrderOf x ≤ (n * M) ^ n) ∧ (∀ d : ℕ, 1 ≤ d → Nonempty (matCoker (Matrix.of fun (_ _ : Fin 1) => (d : ℤ)) ≃ₗ[ℤ] ZMod d)) := by sorry

end OMA.S_mo_477045
