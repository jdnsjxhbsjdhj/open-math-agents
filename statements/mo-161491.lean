import Mathlib

namespace OMA.S_mo_161491

/-!
# Flat Hermitian metrics: skew-Hermitian curvature, unitary holonomy, and indefinite signature

Source: https://mathoverflow.net/q/161491 (question body asks what advantage a flat Hermitian
metric h on a holomorphic vector bundle E has over merely a flat connection nabla; comment C2
contrasts this with the indefinite intersection Hermitian form in polarized VHS).

Formalized here are the exact Hermitian-metric, unitarity, and indefinite-signature identities:
(1) exact infinitesimal skew-Hermitian Lie-algebra condition: if a differentiable matrix path
    U : R -> Matrix (Fin n) (Fin n) C satisfies U(0) = 1 and preserves a constant Hermitian form
    H (U(t)^H * H * U(t) = H), then A = U'(0) satisfies A^H * H + H * A = 0 (and for H = 1,
    A is skew-Hermitian: A^H = -A, forcing all eigenvalues of A to be purely imaginary!);
(2) exact unitary holonomy consequences (for any U with U^H * U = 1): norm preservation
    ||U * v|| = ||v||, unit-circle determinant |det U| = 1, and every eigenvalue lam of U lies
    on the unit circle ||lam|| = 1 (boundedness of all holonomy orbits — impossible for a general
    flat GL(n, C) connection!);
(3) exact indefinite-signature contrast (comment C2): the Hermitian form H = diag(1, -1) is
    Hermitian and non-degenerate (det H = -1), yet the 1-parameter boost group
    B(t) = [[cosh t, sinh t], [sinh t, cosh t]] preserves H (B(t)^H * H * B(t) = H) while having
    unbounded entry cosh t -> +infty as t -> +infty!

Not formalized: Gauss-Manin connections on polarized variations of Hodge structure or Griffiths'
period domain curvature computations.

Credit: @yhay81
-/

def indefH : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![0, -1]]

noncomputable def boostB (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![Real.cosh t, Real.sinh t], ![Real.sinh t, Real.cosh t]]

theorem main : (∀ (n : ℕ) (U : Fin n → Fin n → ℝ → ℂ) (H : Matrix (Fin n) (Fin n) ℂ), (∀ i j, DifferentiableAt ℝ (U i j) 0) → (∀ i j, U i j 0 = if i = j then 1 else 0) → (∀ t : ℝ, (Matrix.of (fun i j => U i j t)).conjTranspose * H * Matrix.of (fun i j => U i j t) = H) → let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun i j => deriv (U i j) 0); A.conjTranspose * H + H * A = 0) ∧ (∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ), U.conjTranspose * U = 1 → (∀ v : Fin n → ℂ, (∑ i : Fin n, ‖U.mulVec v i‖ ^ 2) = ∑ i : Fin n, ‖v i‖ ^ 2) ∧ ‖U.det‖ = 1 ∧ (∀ (lam : ℂ) (v : Fin n → ℂ), v ≠ 0 → U.mulVec v = lam • v → ‖lam‖ = 1)) ∧ (indefH.conjTranspose = indefH ∧ indefH.det = -1 ∧ (∀ t : ℝ, (boostB t).conjTranspose * indefH * boostB t = indefH) ∧ Filter.Tendsto (fun t : ℝ => (boostB t 0 0).re) Filter.atTop Filter.atTop) := by sorry

end OMA.S_mo_161491
