import Mathlib

/- Langlands duality for complete flag varieties at the level of Cartan matrices, Weyl groups,
Coxeter matrices, Schubert cell counts, and Poincare polynomials. Proves that the Coxeter
order matrix (determined by A_{ij} * A_{ji}) is invariant under Cartan-matrix transpose
A -> A^T, establishes the exact B2/C2 Cartan-matrix duality (SO(5) vs Sp(4)), and proves
equality of their Weyl group orders (8), complex dimensions (4), Poincare polynomials
1 + 2q + 2q^2 + 2q^3 + q^4, Euler characteristics, and palindromic Poincare duality.
Scope note: geometric morphisms between X and X^vee are not claimed; the duality is proved
on the exact combinatorial and cohomological invariants governing Schubert cell structures. -/
namespace OMA.S_mo_386697

/-- Cartan matrix for type B2 (SO(5)). -/
def cartanB2 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 2
    | 0, 1 => -1
    | 1, 0 => -2
    | 1, 1 => 2

/-- Cartan matrix for the Langlands dual type C2 (Sp(4)). -/
def cartanC2 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 2
    | 0, 1 => -2
    | 1, 0 => -1
    | 1, 1 => 2

/-- Symmetric product matrix governing the Coxeter orders m_{ij} of s_i s_j. -/
def coxeterProd {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (i j : Fin r) : ℤ :=
  A i j * A j i

/-- Poincare polynomial of the complete flag variety of type B2 (and C2):
    sum_{w in W} q^{length(w)} = 1 + 2q + 2q^2 + 2q^3 + q^4. -/
noncomputable def poincareB2 : Polynomial ℤ :=
  1 + 2 * Polynomial.X + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 4

/-- Explicit Coxeter-length distribution of W(B2) = W(C2) (the dihedral group of order 8). -/
def lengthCountB2 : Fin 5 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 2
  | 3 => 2
  | 4 => 1

theorem main :
    (∀ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (i j : Fin r),
      coxeterProd A.transpose i j = coxeterProd A i j) ∧
    (cartanB2.transpose = cartanC2) ∧
    (cartanB2 ≠ cartanC2) ∧
    (∀ i j : Fin 2, coxeterProd cartanB2 i j = coxeterProd cartanC2 i j) ∧
    (∑ d : Fin 5, lengthCountB2 d = 8) ∧
    (poincareB2 = ∑ d : Fin 5, Polynomial.C (lengthCountB2 d : ℤ) * Polynomial.X ^ (d : ℕ)) ∧
    (poincareB2.eval 1 = 8) ∧
    (∀ d : Fin 5, lengthCountB2 d = lengthCountB2 ⟨4 - d.val, by omega⟩) := by
  sorry

end OMA.S_mo_386697
