import Mathlib.Probability.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# White noise and the Dirichlet Poisson equation in spectral coordinates
Source: https://mathoverflow.net/questions/414321
See also https://mathoverflow.net/a/438106 for the evolution problem.

Take an orthonormal Dirichlet eigenbasis with positive eigenvalues λₙ.
The coordinates of spatial white noise in that basis are independent
standard normals. We only use unit second moments and independence
of the events that their squares are at least one, of common positive
probability. By Parseval an L² right hand side would have summable
squared coordinates. We rule this out almost surely.

We then solve the stationary problem in the dual of the finite span
of eigenfunctions: test against any finite linear combination and put
the Laplacian on the test. This determines all coefficients uniquely.
Inverse-square summability of the eigenvalues suffices for the solution
itself to have square-summable coefficients almost surely. No H¹ or
pointwise boundary trace is asserted.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OMA.S_mo_414321

def solves (lam b u : ℕ → ℝ) : Prop :=
  ∀ (s : Finset ℕ) (c : ℕ → ℝ),
    ∑ i ∈ s, c i * lam i * u i = ∑ i ∈ s, c i * b i

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ξ : ℕ → Ω → ℝ) (lam : ℕ → ℝ) (p : ℝ≥0∞),
    (∀ n, 0 < lam n) → p ≠ 0 →
    (∀ n, MeasurableSet {ω | 1 ≤ (ξ n ω)^2}) →
    iIndepSet (fun n => {ω | 1 ≤ (ξ n ω)^2}) P →
    (∀ n, P {ω | 1 ≤ (ξ n ω)^2} = p) →
    (∀ n, Integrable (fun ω => (ξ n ω)^2) P) →
    (∀ n, ∫ ω, (ξ n ω)^2 ∂P = 1) →
    P {ω | ¬ Summable fun n => (ξ n ω)^2} = 1 ∧
    (∀ ω u, solves lam (fun n => ξ n ω) u ↔ u = fun n => ξ n ω / lam n) ∧
    (Summable (fun n => 1 / (lam n)^2) →
      ∀ᵐ ω ∂P, Summable fun n => (ξ n ω / lam n)^2) := by
  sorry

end OMA.S_mo_414321
