import Mathlib

/- Restriction (pullback to the slice t = 0) of a vector valued distribution under the Hormander wavefront condition, in Fourier form and with values in a Banach space X, finite or infinite dimensional. Let F(tau, xi) be the Fourier transform of a localised X valued distribution, of polynomial growth everywhere and of decay in a cone around the conormal direction xi = 0. Then the slice transform, the integral of F over tau, converges absolutely, is continuous in xi with polynomial growth (so it is again the transform of a tempered X valued distribution), and is the limit of every mollified slice. No polarisation or finite dimensionality is used. This is the sufficiency direction for a model slice; necessity, general locally convex X and coordinate invariance are not formalised. -/
namespace OMA.S_mo_425839

open MeasureTheory Filter Topology

theorem main : ∀ (E X : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (F : ℝ × E → X) (C c : ℝ) (M : ℕ), Continuous F → 0 ≤ C → 0 < c →
    (∀ τ ξ, ‖F (τ, ξ)‖ ≤ C * (1 + |τ| + ‖ξ‖) ^ M) →
    (∀ τ ξ, ‖ξ‖ ≤ c * |τ| → ‖F (τ, ξ)‖ ≤ C * ((1 + |τ|) ^ 2)⁻¹) →
    (∀ ξ, Integrable (fun τ => F (τ, ξ))) ∧
    (∃ K : ℝ, ∀ ξ, ‖∫ τ, F (τ, ξ)‖ ≤ K * (1 + ‖ξ‖) ^ (M + 1)) ∧
    Continuous (fun ξ => ∫ τ, F (τ, ξ)) ∧
    (∀ χ : ℝ → ℝ, Continuous χ → (∀ s, |χ s| ≤ 1) → χ 0 = 1 → ∀ ξ,
      Tendsto (fun ε : ℝ => ∫ τ, χ (ε * τ) • F (τ, ξ)) (𝓝 0) (𝓝 (∫ τ, F (τ, ξ)))) := by
  sorry

end OMA.S_mo_425839
