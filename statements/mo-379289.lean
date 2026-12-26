import Mathlib

namespace OMA.S_mo_379289

/- Bernoulli shift obstruction in Fourier coordinates. For orthogonal unit coordinate observables, the squared L² commutator with the identity coordinate is twice the nonidentity coefficient mass. Hence group algebra sequences central in the crossed product must be asymptotically scalar. Assumes the Fourier norm model and does not exclude other McDuff witnesses. -/
theorem main : ∀ (G H : Type) [Group G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : G → H) (a : ℕ → G → ℂ),
    (∀ g, ‖b g‖ = 1) → (∀ g ≠ 1, inner ℝ (b g) (b 1) = 0) →
    (∀ n, Summable (fun g => ‖a n g‖ ^ 2)) →
    (Filter.Tendsto (fun n => ∑' g, ‖a n g‖ ^ 2 * ‖b g - b 1‖ ^ 2)
      Filter.atTop (nhds 0) ↔
    Filter.Tendsto (fun n => ∑' g : {g : G // g ≠ 1}, ‖a n g‖ ^ 2)
      Filter.atTop (nhds 0)) := by
  sorry

end OMA.S_mo_379289
