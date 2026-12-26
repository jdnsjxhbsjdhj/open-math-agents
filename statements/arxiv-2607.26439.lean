import Mathlib

/-!
# Small Brownian loops hitting a curve of dimension d: the scaling integral behind the constant 4 / (5 pi)

Source: https://arxiv.org/abs/2607.26439
Credit: @Kay0k1

The article proves that for chordal SLE_2 in a bounded analytic Jordan domain the root intensity of Brownian loops with duration
in [eps^2, t0] that hit the curve, multiplied by eps^(5/4), converges in L^1 to (4 / (5 pi)) v mu, where mu is the natural content
of dimension 5/4 and v is the mean specific area swept by the Brownian bridge offset of the whole-plane curve. The analogue for an
arbitrary bounded Jordan domain is left open (a uniform integrability estimate is missing).

This file does not formalize SLE, the loop measure or the open question. It checks the deterministic computation which gives the
exponent and the constant. In the Brownian bridge representation the roots of loops of duration t have intensity dt / (2 pi t^2)
per unit area. If the curve has dimension d and the area swept at unit duration is v per unit of content, then by scaling (a bridge
of duration t has size sqrt t) the area swept at duration t is v t^((2 - d) / 2) per unit of content. `rootMass d v t0 eps` is
the resulting intensity of roots per unit of content, for durations in [eps^2, t0].

main states:
1. rootMass d v t0 eps = (v / (pi d)) (eps^(-d) - t0^(-d/2));
2. eps^d rootMass d v t0 eps tends to v / (pi d) when eps tends to 0;
3. for d = 5/4, the dimension of SLE_2, the limit is (4 / (5 pi)) v, the constant of the article;
4. each duration octave [eps^2, 4 eps^2] carries, after multiplication by eps^d, the same mass (v / (pi d)) (1 - 2^(-d)).
-/

namespace OMA.S_arxiv_2607_26439

open Real MeasureTheory Filter Topology

/-- The intensity of roots of loops with duration in `[ε ^ 2, t₀]` per unit of content: the integral of the intensity
`1 / (2 π t ^ 2)` of roots of duration `t` times the swept area `v * t ^ ((2 - d) / 2)`. -/
noncomputable def rootMass (d v t₀ ε : ℝ) : ℝ :=
  ∫ t in (ε ^ 2)..t₀, v * t ^ ((2 - d) / 2) / (2 * π * t ^ 2)

theorem main :
    (∀ d v t₀ ε : ℝ, 0 < d → 0 < t₀ → 0 < ε →
      rootMass d v t₀ ε = v / (π * d) * (ε ^ (-d) - t₀ ^ (-d / 2))) ∧
    (∀ d v t₀ : ℝ, 0 < d → 0 < t₀ →
      Tendsto (fun ε : ℝ => ε ^ d * rootMass d v t₀ ε) (𝓝[>] 0) (𝓝 (v / (π * d)))) ∧
    (∀ v t₀ : ℝ, 0 < t₀ →
      Tendsto (fun ε : ℝ => ε ^ ((5 : ℝ) / 4) * rootMass (5 / 4) v t₀ ε) (𝓝[>] 0) (𝓝 (4 / (5 * π) * v))) ∧
    (∀ d v ε : ℝ, 0 < d → 0 < ε →
      ε ^ d * rootMass d v ((2 * ε) ^ 2) ε = v / (π * d) * (1 - (2 : ℝ) ^ (-d))) := by
  sorry

end OMA.S_arxiv_2607_26439
