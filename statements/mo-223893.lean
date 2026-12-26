import Mathlib

/-!
MathOverflow 223893: Cheeger Muller for a unimodular, non orthogonal flat bundle on the circle.

The flat real line bundle over the circle R/Z with holonomy exp (-c) is trivialised so that its
flat connection is d + c dt, and it carries the standard (non parallel) fibre metric. The twisted
differential is dTw c, its formal adjoint for this metric is dTwAdj c, and the twisted Laplacians
on functions and on one forms are dTwAdj c (dTw c) and dTw c (dTwAdj c).

1. The Fourier modes are eigenfunctions of both Laplacians with eigenvalue (2 pi k)^2 + c^2.
2. For c nonzero the spectral zeta function has an analytic continuation from Re s > 1/2 to the
   convex neighbourhood Dom of 0 (which avoids the pole at 1/2), any two continuations have the
   same derivative at 0, and the zeta regularised log determinant -zeta'(0) equals
   2 log |2 sinh (c/2)|.
3. For a direct sum of such bundles with holonomy A = diag (exp (-c j)), the zeta regularised log
   determinant of the Laplacian equals 2 log |det (1 - A)| - log det A, so it equals the
   Reidemeister torsion term 2 log |det (1 - A)| exactly when A is unimodular.
-/

namespace OMA.S_mo_223893

/-- Twisted differential for the connection d + c dt. -/
noncomputable def dTw (c : ℝ) (f : ℝ → ℂ) : ℝ → ℂ := fun t => deriv f t + (c : ℂ) * f t

/-- Formal adjoint of dTw c for the standard fibre metric. -/
noncomputable def dTwAdj (c : ℝ) (g : ℝ → ℂ) : ℝ → ℂ := fun t => -deriv g t + (c : ℂ) * g t

/-- The k-th Fourier mode on R/Z. -/
noncomputable def mode (k : ℤ) (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * k * t)

/-- Eigenvalue of the twisted Laplacian on the k-th mode. -/
noncomputable def eig (c : ℝ) (k : ℤ) : ℝ := (2 * Real.pi * k) ^ 2 + c ^ 2

/-- Spectral zeta function of the twisted Laplacian (convergent for Re s > 1/2). -/
noncomputable def specZeta (c : ℝ) (s : ℂ) : ℂ := ∑' k : ℤ, ((eig c k : ℝ) : ℂ) ^ (-s)

/-- A convex open neighbourhood of 0 meeting the half plane Re s > 1/2 and avoiding s = 1/2. -/
def Dom : Set ℂ :=
  {s | -1 / 4 < s.re ∧ s.re < 1 ∧ -1 < s.im ∧ s.im < 1 ∧ 2 * s.re - 1 < s.im}

/-- F is an analytic continuation of the spectral zeta function to Dom. -/
def IsContinuation (c : ℝ) (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F Dom ∧ ∀ s ∈ Dom, 1 / 2 < s.re → F s = specZeta c s

/-- Holonomy of the direct sum of the line bundles with parameters c j. -/
noncomputable def hol {n : ℕ} (c : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun j => Real.exp (-c j)

theorem main :
    (∀ (c : ℝ) (k : ℤ), dTwAdj c (dTw c (mode k)) = fun t => (eig c k : ℂ) * mode k t) ∧
    (∀ (c : ℝ) (k : ℤ), dTw c (dTwAdj c (mode k)) = fun t => (eig c k : ℂ) * mode k t) ∧
    (∀ c : ℝ, c ≠ 0 → (∃ F, IsContinuation c F) ∧
      ∀ F, IsContinuation c F → -deriv F 0 = ((2 * Real.log |2 * Real.sinh (c / 2)| : ℝ) : ℂ)) ∧
    (∀ (n : ℕ) (c : Fin n → ℝ), (∀ j, c j ≠ 0) →
      ∀ F : Fin n → ℂ → ℂ, (∀ j, IsContinuation (c j) (F j)) →
        (∑ j, -deriv (F j) 0 =
            ((2 * Real.log |(1 - hol c).det| - Real.log (hol c).det : ℝ) : ℂ)) ∧
        (∑ j, -deriv (F j) 0 = ((2 * Real.log |(1 - hol c).det| : ℝ) : ℂ) ↔
            (hol c).det = 1)) := by
  sorry

end OMA.S_mo_223893
