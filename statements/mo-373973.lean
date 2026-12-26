import Mathlib

/- MathOverflow 373973: can the Hawking area theorem be proved without cosmic censorship.
Model of one null generator: f is the square root of the cross sectional area element as a function
of the affine parameter. The Raychaudhuri equation with the null energy condition says f is concave.
The total area is the integral of f squared over the set of generators. -/
namespace OMA.S_mo_373973

open MeasureTheory

theorem main :
    (∀ f : ℝ → ℝ, ConcaveOn ℝ (Set.Ici 0) f → (∀ x, 0 ≤ x → 0 ≤ f x) →
        MonotoneOn f (Set.Ici 0)) ∧
    (∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (f : X → ℝ → ℝ),
        (∀ p, ConcaveOn ℝ (Set.Ici 0) (f p)) → (∀ p x, 0 ≤ x → 0 ≤ f p x) →
        (∀ x, 0 ≤ x → Integrable (fun p => f p x ^ 2) μ) →
        MonotoneOn (fun x => ∫ p, f p x ^ 2 ∂μ) (Set.Ici 0)) ∧
    (∀ T : ℝ, 0 < T → ∃ f : ℝ → ℝ, ConcaveOn ℝ (Set.Ico 0 T) f ∧
        (∀ x ∈ Set.Ico 0 T, 0 < f x) ∧ StrictAntiOn f (Set.Ico 0 T)) ∧
    (∀ (f : ℝ → ℝ) (L a b : ℝ), ConcaveOn ℝ (Set.Icc 0 L) f → (∀ x ∈ Set.Icc 0 L, 0 ≤ f x) →
        0 ≤ a → a < b → b ≤ L → f b < f a → L ≤ b + f b * (b - a) / (f a - f b)) := by
  sorry

end OMA.S_mo_373973
