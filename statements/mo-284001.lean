import Mathlib

namespace OMA.S_mo_284001

/-!
# Connes-Moscovici transverse signature operator D |D| = Q: spectrum bijection and vertical/horizontal squares

Source: https://mathoverflow.net/q/284001 (question body recalls the Connes-Moscovici
transverse signature operator D defined by D |D| = Q with Q = (d_V d_V* - d_V* d_V) + (d_H + d_H*)
on the metric bundle P = GL^+(M)/SO(n), and asks what the spectrum of D looks like).

Formalized here are the exact spectral and operator-algebraic relations governing D and Q:
(1) exact real spectral bijection for D |D| = Q: defining sgnSqrt(q) = sqrt(q) if q >= 0
    and -sqrt(-q) if q < 0, we have lam * |lam| = q iff lam = sgnSqrt(q) for all lam, q in R,
    and sgnSqrt is odd and strictly increasing (so the spectrum of D is obtained pointwise from
    the spectrum of Q via q |-> sgn(q) sqrt(|q|));
(2) exact vertical signature operator Q_V = d d^T - d^T d (for any finite-dimensional matrix
    d with d^2 = 0): Q_V is symmetric, Q_V^2 = (d d^T)^2 + (d^T d)^2 (vanishing cross terms),
    and Q_V is positive semidefinite on ker(d) and negative semidefinite on ker(d^T);
(3) exact horizontal Dirac-type operator Q_H = d + d^T: symmetric, and when d^2 = 0,
    Q_H^2 = d d^T + d^T d (positive semidefinite Hodge Laplacian);
(4) exact fiber dimension of the metric bundle GL^+(n, R) / SO(n):
    n^2 - n(n-1)/2 = n(n+1)/2 (matching symmetric positive-definite n x n matrices).

Not formalized: the hypoelliptic pseudodifferential calculus or Weyl asymptotics for D on
curved manifolds.

Credit: @yhay81
-/

noncomputable def sgnSqrt (q : ℝ) : ℝ := if 0 ≤ q then Real.sqrt q else -Real.sqrt (-q)

theorem main : (∀ (lam q : ℝ), lam * |lam| = q ↔ lam = sgnSqrt q) ∧ (∀ q : ℝ, sgnSqrt (-q) = -sgnSqrt q) ∧ StrictMono sgnSqrt ∧ (∀ (m : ℕ) (d : Matrix (Fin m) (Fin m) ℝ), d * d = 0 → let QV := d * d.transpose - d.transpose * d; let QH := d + d.transpose; QV.transpose = QV ∧ QV * QV = (d * d.transpose) * (d * d.transpose) + (d.transpose * d) * (d.transpose * d) ∧ (∀ v : Fin m → ℝ, d.mulVec v = 0 → 0 ≤ v ⬝ᵥ QV.mulVec v) ∧ (∀ v : Fin m → ℝ, d.transpose.mulVec v = 0 → v ⬝ᵥ QV.mulVec v ≤ 0) ∧ QH.transpose = QH ∧ QH * QH = d * d.transpose + d.transpose * d ∧ (∀ v : Fin m → ℝ, 0 ≤ v ⬝ᵥ (QH * QH).mulVec v)) ∧ (∀ n : ℕ, n ^ 2 - n * (n - 1) / 2 = n * (n + 1) / 2) := by sorry

end OMA.S_mo_284001
