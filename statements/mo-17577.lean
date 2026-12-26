import Mathlib

/- A rigorous infinite dimensional localisation formula in the Gaussian case. On the infinite product Gaussian space (the Fourier mode space of Wiener measure) take a circle invariant quadratic Hamiltonian with summable nonnegative weights. The integral of exp(-tH) exists and equals the contribution of the single fixed point, the infinite product of inverse weights (a Fredholm determinant). For the loop space weights x squared over (2 pi n) squared it evaluates to the A hat factor (x/2)/sinh(x/2) appearing in the Atiyah Witten derivation of the index theorem. Only quadratic Hamiltonians are treated; no general localisation theorem for interacting path integrals is claimed. -/
namespace OMA.S_mo_17577
open MeasureTheory ProbabilityTheory Filter Topology

/-- Two independent standard Gaussians for every mode. -/
noncomputable def modes : Measure (ℕ → ℝ × ℝ) :=
  Measure.infinitePi fun _ : ℕ => (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- The rotation invariant quadratic Hamiltonian with weights lam. -/
noncomputable def ham (lam : ℕ → ℝ) (ω : ℕ → ℝ × ℝ) : ℝ :=
  ∑' n, lam n * ((ω n).1 ^ 2 + (ω n).2 ^ 2) / 2

theorem main : (∀ (lam : ℕ → ℝ), (∀ n, 0 ≤ lam n) → Summable lam → ∀ t : ℝ, 0 ≤ t →
      (∀ᵐ ω ∂modes, Summable fun n => lam n * ((ω n).1 ^ 2 + (ω n).2 ^ 2) / 2) ∧
      Tendsto (fun N => ∏ n ∈ Finset.range N, (1 + t * lam n)⁻¹) atTop
        (𝓝 (∫ ω, Real.exp (-(t * ham lam ω)) ∂modes))) ∧
    (∀ x : ℝ, x ≠ 0 →
      ∫ ω, Real.exp (-(ham (fun n => x ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2)) ω)) ∂modes
        = (x / 2) / Real.sinh (x / 2)) := by
  sorry

end OMA.S_mo_17577
