import Mathlib

namespace OMA.S_mo_376877

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory

/-- Infinite-dimensional centred Gaussian product measure (white noise) of variance t. -/
noncomputable def wn (t : ℝ≥0) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => gaussianReal 0 t)

theorem main : (∀ (G : Type) [MeasurableSpace G] [AddCommMonoid G] [MeasurableAdd₂ G]
      (α β : Measure G) [SFinite α] [SFinite β] (V : G → ℝ≥0∞), Measurable V →
      (((α.prod β).withDensity (fun p => V (p.1 + p.2))).map Prod.fst
          = α.withDensity (fun T => ∫⁻ R, V (T + R) ∂β)) ∧
      (((α.prod β).withDensity (fun p => V (p.1 + p.2))).map (fun p => p.1 + p.2)
          = (α ∗ β).withDensity V)) ∧
    ((∀ s t : ℝ≥0, gaussianReal 0 s ∗ gaussianReal 0 t = gaussianReal 0 (s + t)) ∧
      (∀ t : ℝ≥0, t ≠ 0 → gaussianReal 0 2 ≪ gaussianReal 0 t) ∧
      ¬ (∀ᵐ T ∂(gaussianReal 0 1),
          (gaussianReal 0 2).rnDeriv (gaussianReal 0 1) T
            = ∫⁻ R, (gaussianReal 0 2).rnDeriv (gaussianReal 0 2) (T + R) ∂(gaussianReal 0 1))) ∧
    ((∀ t : ℝ≥0, IsProbabilityMeasure (wn t)) ∧
      ∀ s t : ℝ≥0, s ≠ t → ∀ ν : Measure (ℕ → ℝ), ν ≪ wn s → ν ≪ wn t → ν = 0) := by
  sorry

end OMA.S_mo_376877
