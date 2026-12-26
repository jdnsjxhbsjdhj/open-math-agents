import Mathlib

/-!
# Integrable systems with Fano phase space

Source: https://mathoverflow.net/questions/283586

The post asks for integrable systems whose phase space is a symplectic Fano manifold, and mentions
CP^n and the flag variety F_3. Main verifies the Gelfand-Zeitlin system on all complex
Grassmannians, and complete integrability at explicit points of CP^(N-1).

The Grassmannian of r-planes in C^N is the set of Hermitian N x N matrices P with P^2 = P and trace
r, an orbit of the unitary group in the Hermitian matrices. The tangent space at P consists of the
Hermitian X with P X + X P = X. The Kirillov-Kostant-Souriau form is i trace(P [X, Y]) and the
complex structure is X -> i [P, X]. The Gelfand-Zeitlin integrals are the traces of the powers of
the leading principal submatrices of P.
-/

namespace OMA.S_mo_283586

open Matrix

/-- Complex N x N matrices. -/
abbrev Mat (N : ℕ) : Type := Matrix (Fin N) (Fin N) ℂ

/-- P is a point of a Grassmannian: a Hermitian projection. -/
def IsPoint {N : ℕ} (P : Mat N) : Prop := P.IsHermitian ∧ P * P = P

/-- X is a tangent vector at P. -/
def IsTangent {N : ℕ} (P X : Mat N) : Prop := X.IsHermitian ∧ P * X + X * P = X

/-- The Kirillov-Kostant-Souriau symplectic form at P. -/
noncomputable def omega {N : ℕ} (P X Y : Mat N) : ℝ :=
  (Complex.I * (P * (X * Y - Y * X)).trace).re

/-- The complex structure at P. -/
noncomputable def cplx {N : ℕ} (P X : Mat N) : Mat N := Complex.I • (P * X - X * P)

/-- V is the value at P of the Hamiltonian vector field of f: the derivative of f in the direction
of any tangent vector Y is omega (V, Y). -/
def IsHamiltonian {N : ℕ} (P : Mat N) (f : Mat N → ℝ) (V : Mat N) : Prop :=
  IsTangent P V ∧
    ∀ Y, IsTangent P Y → HasDerivAt (fun t : ℝ => f (P + (t : ℂ) • Y)) (omega P V Y) 0

/-- The projection onto the first k coordinates. -/
noncomputable def cut (N k : ℕ) : Mat N := Matrix.diagonal (fun i => if i.1 < k then 1 else 0)

/-- The Gelfand-Zeitlin integral: the trace of the a-th power of the leading k x k submatrix. -/
noncomputable def gz (N k a : ℕ) (A : Mat N) : ℝ := ((cut N k * A * cut N k) ^ a).trace.re

theorem main : ∀ N : ℕ,
    (∀ P : Mat N, IsPoint P →
      (∀ X, IsTangent P X → IsTangent P (cplx P X) ∧ cplx P (cplx P X) = -X ∧
        (X ≠ 0 → 0 < omega P X (cplx P X)) ∧
        ∀ Y, IsTangent P Y → omega P (cplx P X) (cplx P Y) = omega P X Y) ∧
      ∃ V : ℕ → ℕ → Mat N, (∀ k a, IsHamiltonian P (gz N k a) (V k a)) ∧
        ∀ k a l b, omega P (V k a) (V l b) = 0) ∧
    (∀ v : Fin N → ℂ, ∑ i, v i * star (v i) = 1 → (∀ i, v i ≠ 0) →
      let P : Mat N := Matrix.vecMulVec v (star v)
      IsPoint P ∧
      ∃ V : Fin N → Mat N, (∀ j, IsHamiltonian P (fun A => (A j j).re) (V j)) ∧
        (∀ i j, omega P (V i) (V j) = 0) ∧
        (∀ Y, IsTangent P Y → (∀ j, omega P (V j) Y = 0) → ∃ c : Fin N → ℝ,
          Y = ∑ j, (c j : ℂ) • V j) ∧
        (∀ c : Fin N → ℝ, ∑ j, (c j : ℂ) • V j = 0 ↔ ∀ i j, c i = c j)) := by
  sorry

end OMA.S_mo_283586
