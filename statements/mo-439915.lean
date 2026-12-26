import Mathlib

/-! The Polchinski flow equation for a regularised lattice propagator. The covariance is written in a
fixed eigenbasis (Fourier modes) C t = sum of c t i times e i e i, so the Gaussian field with covariance
C t is the sum of sqrt (c t i) xi i e i with independent standard normal variables xi i. The function f
is the Boltzmann weight exp (-lambda V). Modes may vanish identically (zero momentum). -/

open MeasureTheory ProbabilityTheory
open scoped Topology

namespace OMA.S_mo_439915

/-- Independent standard Gaussians. -/
noncomputable def γ (ι : Type) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => gaussianReal 0 1

/-- The Gaussian convolution of f with covariance at scale t. -/
noncomputable def Z {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : ι → E) (f : E → ℝ) (c : ℝ → ι → ℝ) (t : ℝ) (φ : E) : ℝ :=
  ∫ ξ, f (φ + ∑ i, (Real.sqrt (c t i) * ξ i) • e i) ∂γ ι

/-- The effective action. -/
noncomputable def G {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : ι → E) (f : E → ℝ) (c : ℝ → ι → ℝ) (t : ℝ) (φ : E) : ℝ :=
  Real.log (Z e f c t φ)

/-- Derivative of F at φ in the direction v. -/
noncomputable def D {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) (F : E → ℝ)
    (φ : E) : ℝ :=
  deriv (fun s : ℝ => F (φ + s • v)) 0

theorem main :
    ∀ (ι E : Type) [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
      (e : ι → E) (f : E → ℝ) (M : ℝ) (c c' : ℝ → ι → ℝ) (t0 : ℝ),
      ContDiff ℝ 2 f → (∀ φ, 0 < f φ) →
      (∀ φ, |f φ| ≤ M ∧ ‖fderiv ℝ f φ‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ f) φ‖ ≤ M) →
      (∀ i, ∀ᶠ t in 𝓝 t0, HasDerivAt (fun s => c s i) (c' t i) t) →
      (∀ i, ContinuousAt (fun t => c' t i) t0) →
      (∀ i, 0 < c t0 i ∨ ∀ᶠ t in 𝓝 t0, c t i = 0) →
      ∀ φ : E,
        HasDerivAt (fun t => Z e f c t φ)
          ((1 / 2) * ∑ i, c' t0 i * D (e i) (D (e i) (Z e f c t0)) φ) t0 ∧
        HasDerivAt (fun t => G e f c t φ)
          ((1 / 2) * ∑ i, c' t0 i *
            (D (e i) (D (e i) (G e f c t0)) φ + (D (e i) (G e f c t0) φ) ^ 2)) t0 := by
  sorry

end OMA.S_mo_439915
