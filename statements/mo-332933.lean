import Mathlib

/- Algebraic theory of sl_2-opers over a commutative ring R with a derivation D.
Defines the oper connection matrix A(q) = [[0, 1], [q, 0]] and the gauge action
g . A = g * A * g^(-1) - (Dg) * g^(-1) of lower-triangular unipotent matrices
u(w) = [[1, 0], [w, 1]]. Proves: (1) A(q) has trace zero (lies in sl_2),
(2) flat sections (D - A(q))(u, v) = 0 are equivalent to v = D u and the scalar
Sturm-Liouville equation D^2 u - q u = 0, (3) the Miura transformation:
gauging A(q) by u(-w) lands in the Borel subalgebra with diagonal (w, -w) and
superdiagonal 1 if and only if q = w^2 - D w (the Riccati equation), and
(4) uniqueness of the oper representative in a unipotent gauge orbit
(u(t) . A(q1) = A(q2) implies t = 0 and q1 = q2).
Scope note: formalizes the local algebraic sl_2-oper gauge slice, Miura-Riccati
map, and scalar differential operator correspondence; does not formalize the full
Beilinson-Drinfeld equivalence of D-modules on Bun_G and coherent sheaves on Loc_G'. -/
namespace OMA.S_mo_332933

abbrev Mat2 (R : Type*) := Matrix (Fin 2) (Fin 2) R

def operMat {R : Type*} [Ring R] (q : R) : Mat2 R :=
  !![0, 1; q, 0]

def borelMat {R : Type*} [Ring R] (w : R) : Mat2 R :=
  !![w, 1; 0, -w]

def unip {R : Type*} [Ring R] (w : R) : Mat2 R :=
  !![1, 0; w, 1]

def unipInv {R : Type*} [Ring R] (w : R) : Mat2 R :=
  !![1, 0; -w, 1]

def matDeriv {R : Type*} [CommRing R] (D : Derivation ℤ R R) (M : Mat2 R) : Mat2 R :=
  fun i j => D (M i j)

def gaugeAct {R : Type*} [CommRing R] (D : Derivation ℤ R R) (w : R) (A : Mat2 R) : Mat2 R :=
  unip w * A * unipInv w - matDeriv D (unip w) * unipInv w

theorem main : ∀ (R : Type) [CommRing R] (D : Derivation ℤ R R),
    (∀ q : R, Matrix.trace (operMat q) = 0) ∧
    (∀ q u v : R,
      (D u - v = 0 ∧ D v - q * u = 0) ↔ (v = D u ∧ D (D u) - q * u = 0)) ∧
    (∀ q w : R, gaugeAct D (-w) (operMat q) = borelMat w ↔ q = w ^ 2 - D w) ∧
    (∀ q₁ q₂ t : R, gaugeAct D t (operMat q₁) = operMat q₂ → t = 0 ∧ q₁ = q₂) := by
  sorry

end OMA.S_mo_332933
