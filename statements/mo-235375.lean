import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Theta functions and white noise

Source: https://mathoverflow.net/questions/235375
Credit: @yuanli19960805

The question asks whether the plotted real theta waveforms look like white
noise as the damping tends to zero and how much mixing there is. We use the
period-one quadratic theta convention q = exp(−a + 2πix). Thus 1 + 2 wave a x
is the real part of the sum of q^(n²) over all integers n. Here x is the
coordinate along the plot and a > 0 is the damping.

Sample the phase uniformly on one period. We compute the autocovariance at
every lag. At lag 1/4 even the normalized correlation tends to 1/2, ruling
out decorrelation. For the distributional interpretation of white noise,
every translate also annihilates the same nonzero smooth Fourier test. This
persists under arbitrary scalar normalization, whereas nondegenerate white
noise has positive variance on this test.
-/

namespace OMA.S_mo_235375

open Real Filter
open scoped Topology

noncomputable def wave (a x : ℝ) : ℝ :=
  ∑' n : ℕ, exp (-a * ((n : ℝ) + 1)^2) * cos (((n : ℝ) + 1)^2 * (2 * π) * x)

noncomputable def covariance (a h : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, wave a x * wave a (x + h)

theorem main :
    (∀ a : ℝ, 0 < a →
      Continuous (wave a) ∧ Function.Periodic (wave a) 1 ∧
      (∫ x in (0 : ℝ)..1, wave a x) = 0 ∧
      0 < covariance a 0 ∧
      (∀ h : ℝ, covariance a h = wave (2*a) h / 2) ∧
      (∀ u : ℝ, (∫ x in (0 : ℝ)..1, wave a (x + u) * cos (4 * π * x)) = 0)) ∧
    Tendsto (fun a => covariance a (1/4) / covariance a 0) (𝓝[>] 0) (𝓝 (1/2)) := by
  sorry

end OMA.S_mo_235375
