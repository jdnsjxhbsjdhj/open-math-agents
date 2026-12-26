import Mathlib

/- Convergence in the Hilbert scheme of hypersurfaces implies convergence of the integration
   currents, at the level of potentials. A hypersurface of degree at most d in affine space is
   cut out by a polynomial F, and by the Poincare Lelong formula its current of integration (with
   multiplicities) is dd bar of log of the absolute value of F, up to a constant. Hilbert scheme
   convergence is convergence of the coefficients. Then the potentials converge in L1 on every
   compact set, hence also against every continuous compactly supported density, such as the
   coefficients of dd bar of a test form. -/
namespace OMA.S_mo_264533

open MeasureTheory MvPolynomial Filter
open scoped Topology

/-- The potential log of the absolute value of F. -/
noncomputable def pot {n : ℕ} (F : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) : ℝ :=
  Real.log ‖eval z F‖

theorem main : ∀ (n d : ℕ) (Fs : ℕ → MvPolynomial (Fin n) ℂ) (F : MvPolynomial (Fin n) ℂ),
    (∀ i, (Fs i).totalDegree ≤ d) →
    (∀ m, Tendsto (fun i => coeff m (Fs i)) atTop (𝓝 (coeff m F))) → F ≠ 0 →
    (∀ K : Set (Fin n → ℂ), IsCompact K →
      IntegrableOn (pot F) K ∧ (∀ᶠ i in atTop, IntegrableOn (pot (Fs i)) K) ∧
      Tendsto (fun i => ∫ z in K, |pot (Fs i) z - pot F z|) atTop (𝓝 0)) ∧
    (∀ g : (Fin n → ℂ) → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun i => ∫ z, g z * pot (Fs i) z) atTop (𝓝 (∫ z, g z * pot F z))) := by
  sorry

end OMA.S_mo_264533
