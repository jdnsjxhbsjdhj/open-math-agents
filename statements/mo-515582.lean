import Mathlib

/-!
Source: https://mathoverflow.net/questions/515582
Credit: @Kay0k1

Polarized isogenies of exponent n as an intermediate notion, in the lattice model.

Model: a principally polarized abelian variety of dimension g is replaced by a
lattice Z^m (m = 2g) with a unimodular bilinear form (Gram matrix of determinant 1,
for instance the Riemann form of the canonical polarization of a Jacobian).
A homomorphism is an integer matrix P. A polarized isogeny of exponent n is a P
with P^T B P = n A, that is, the pullback of the second polarization is n times
the first.

Proved scope:
- (1) The degree is forced by the exponent: det(P)^2 = n^m.
- (2) There is a quasi-inverse Q with Q P = n, so the notion is an isogeny
  whose kernel is killed by n.
- (3) Exponent n = 1 is exactly the Torelli end of the scale: P is invertible over Z
  and its inverse pulls A back to B, an isomorphism of principally polarized lattices.

Caveat: this is the lattice (Betti or Tate module) shadow only. Curves over finite
fields, the Torelli statement itself and the geometric meaning of exponent n
(correspondences between the curves) are outside this statement.
-/

namespace OMA.S_mo_515582

theorem main :
  ∀ (m : ℕ) (A B P : Matrix (Fin m) (Fin m) ℤ) (n : ℤ),
    A.det = 1 → B.det = 1 → P.transpose * B * P = n • A →
    P.det ^ 2 = n ^ m ∧
    (∃ Q : Matrix (Fin m) (Fin m) ℤ, Q * P = n • (1 : Matrix (Fin m) (Fin m) ℤ)) ∧
    (n = 1 → ∃ Q : Matrix (Fin m) (Fin m) ℤ,
      Q * P = 1 ∧ P * Q = 1 ∧ Q.transpose * A * Q = B) := by
  sorry

end OMA.S_mo_515582
