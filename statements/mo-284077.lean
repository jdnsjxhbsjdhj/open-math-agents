/-
Euler form on a smooth projective threefold: numerical Grothendieck group and P^3 Gram matrix

Source: https://mathoverflow.net/questions/284077
For a smooth projective threefold X over C, the Euler form is
  chi(M, N) = sum_{i=0}^3 (-1)^i dim Ext^i(M, N)
on K_0(X), and the numerical Grothendieck group is K_0^{num}(X) = K_0(X) / ker chi(M, -).
The question asks about computing the matrix form, rank, and nondegeneracy of
chi on K_0^{num}(X) with an appropriate basis.

We formalize the exact bilinear-algebra quotient construction, the explicit
4x4 Gram matrix on P^3, and the Serre-duality symmetry of the Euler polynomial:
1. Numerical quotient construction and nondegeneracy:
   For ANY abelian group V and ANY bi-additive pairing chi : V ->+ (V ->+ Z),
   if the left and right radicals coincide (ker chi = {v | forall w, chi w v = 0},
   as holds on smooth projective varieties by Serre duality!), then chi descends
   to a well-defined bi-additive pairing chiNum on V / ker chi which is
   left-nondegenerate (chiNum x = 0 -> x = 0) AND right-nondegenerate!
2. Explicit Gram matrix of chi on K_0^{num}(P^3) in the full exceptional
   collection basis (O, O(1), O(2), O(3)):
   Define the cubic Hilbert polynomial p3(k) = (k + 1)(k + 2)(k + 3) / 6 and the
   4x4 matrix G_{i,j} = p3(j - i) (for i, j : Fin 4):
   - G = ![![1, 4, 10, 20], ![0, 1, 4, 10], ![0, 0, 1, 4], ![0, 0, 0, 1]];
   - G is upper-unitriangular, so G.det = 1 (unimodular over Z, rank = 4!);
   - G is NOT symmetric (G 0 1 = 4 != 0 = G 1 0)!
3. Exact Serre-duality symmetry of the Euler polynomial on P^3 (omega = O(-4)):
   For ALL integers k in Z (and hence all i, j in Z):
     (k + 1)(k + 2)(k + 3) = -((-k - 4 + 1)(-k - 4 + 2)(-k - 4 + 3)),
   i.e., chi(O(i), O(j)) = -chi(O(j), O(i - 4)) (exact threefold sign (-1)^3 = -1!).

Not formalized: finite generation of K_0^{num}(X) for arbitrary smooth
projective threefolds X (and whether Chow classes form a basis when S_i^2 = 0).

Conventions: abelian groups live in Type; matrices live over Z.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_284077

/-- Cubic Hilbert-polynomial numerator 6 * chi(O, O(k)) on P^3. -/
def hilbP3Num (k : ℤ) : ℤ :=
  (k + 1) * (k + 2) * (k + 3)

/-- Gram matrix of the Euler form on (O, O(1), O(2), O(3)) in K_0^{num}(P^3). -/
def gramP3 : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j => hilbP3Num ((j.val : ℤ) - (i.val : ℤ)) / 6

theorem main : (∀ (V : Type) [AddCommGroup V] (χ : V →+ (V →+ ℤ)), (∀ v : V, (∀ w : V, χ v w = 0) ↔ (∀ w : V, χ w v = 0)) → let R : AddSubgroup V := χ.ker; ∃ χn : (V ⧸ R) →+ ((V ⧸ R) →+ ℤ), (∀ v w : V, χn (QuotientAddGroup.mk v) (QuotientAddGroup.mk w) = χ v w) ∧ (∀ x : V ⧸ R, (∀ y : V ⧸ R, χn x y = 0) → x = 0) ∧ (∀ y : V ⧸ R, (∀ x : V ⧸ R, χn x y = 0) → y = 0)) ∧ (gramP3 = Matrix.of ![![1, 4, 10, 20], ![0, 1, 4, 10], ![0, 0, 1, 4], ![0, 0, 0, 1]] ∧ gramP3.det = 1 ∧ gramP3 0 1 ≠ gramP3 1 0) ∧ (∀ i j : ℤ, hilbP3Num (j - i) = -hilbP3Num (i - 4 - j)) := by sorry

end OMA.S_mo_284077
