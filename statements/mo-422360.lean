import Mathlib

/-!
# Frobenius eigenvalues on cohomology with coefficients in the Laurent series over the field with l elements

Source: https://mathoverflow.net/questions/422360

For a smooth projective variety X over a finite field of characteristic p and a prime l different from p, the post defines
the cohomology with coefficients in the field of Laurent series over F_l, through the sheaves of modules over the rings
F_l[t]/(t^r), and asks whether the eigenvalues of the geometric Frobenius on it are algebraic over F_l, that is, whether
they lie in the subfield F_l of the Laurent series.

Since F_l[t]/(t^r) is a free module of finite rank over F_l, the cohomology with these coefficients is the cohomology
H with coefficients in F_l tensored with F_l[t]/(t^r), and Frobenius acts through the first factor. So the Frobenius
of the post is the base change `extend A` of the matrix A of Frobenius on H, which has entries in F_l.
`main` states, for every prime l and every square matrix A over F_l:
1. the characteristic polynomial of `extend A` has coefficients in F_l;
2. every eigenvalue μ of `extend A` in any field that contains the Laurent series satisfies μ^(l^m) = μ for some
   m > 0, so it lies in a finite field and is algebraic over F_l;
3. every eigenvalue that lies in the field of Laurent series itself is an element of F_l, and an eigenvalue of A;
4. it can happen that no eigenvalue lies in F_l: for `frobE`, a matrix over F_3 with characteristic polynomial
   X^2 - X + 2, there is no eigenvalue in the Laurent series over F_3. This is the Frobenius on H^1 with coefficients
   in F_3 of the elliptic curve y^2 + x y = x^3 + x^2 + 1 over F_2, which has 2 points (one affine point), so that
   the characteristic polynomial of Frobenius is X^2 - X + 2.
-/

namespace OMA.S_mo_422360

open Polynomial

/-- The base change of a matrix over `F_l` to the field of Laurent series over `F_l`. -/
noncomputable def extend {l n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod l)) :
    Matrix (Fin n) (Fin n) (LaurentSeries (ZMod l)) :=
  A.map (algebraMap (ZMod l) (LaurentSeries (ZMod l)))

/-- A matrix over `F_3` with characteristic polynomial `X^2 - X + 2`. -/
def frobE : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![0, 1; 1, 1]

theorem main :
    (∀ (l : ℕ) [Fact l.Prime] (n : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod l)),
      -- 1. the characteristic polynomial is defined over F_l
      (extend A).charpoly = A.charpoly.map (algebraMap (ZMod l) (LaurentSeries (ZMod l))) ∧
      -- 2. the eigenvalues in any extension field lie in a finite field
      (∀ (Ω : Type) [Field Ω] [Algebra (LaurentSeries (ZMod l)) Ω] (μ : Ω),
        ((extend A).charpoly.map (algebraMap (LaurentSeries (ZMod l)) Ω)).IsRoot μ →
        ∃ m : ℕ, 0 < m ∧ μ ^ (l ^ m) = μ) ∧
      -- 3. the eigenvalues in the Laurent series are in F_l
      (∀ μ : LaurentSeries (ZMod l), (extend A).charpoly.IsRoot μ →
        ∃ c : ZMod l, A.charpoly.IsRoot c ∧ μ = algebraMap (ZMod l) (LaurentSeries (ZMod l)) c)) ∧
    -- 4. an example without eigenvalues in F_l
    frobE.charpoly = X ^ 2 - X + C 2 ∧
    (∀ μ : LaurentSeries (ZMod 3), ¬ (extend frobE).charpoly.IsRoot μ) ∧
    Fintype.card {P : ZMod 2 × ZMod 2 // P.2 ^ 2 + P.1 * P.2 = P.1 ^ 3 + P.1 ^ 2 + 1} = 1 := by
  sorry

end OMA.S_mo_422360
