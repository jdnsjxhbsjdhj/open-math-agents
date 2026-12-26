import Mathlib

/- An explicit metric on one open chamber of ordered real marked points. Fix infinity and encode the remaining points by positive consecutive gaps up to scale. The squared speed from pairwise log gap ratios is invariant under time-dependent rescaling and its kernel is exactly the scaling direction. No extension across collisions or identification with a specific compactified metric is claimed. -/
namespace OMA.S_mo_350647

noncomputable def speed {I : Type} [Fintype I] (x v : I → ℝ) : ℝ :=
  ∑ i, ∑ j, (v i / x i - v j / x j)^2

theorem main : ∀ (I : Type) [Fintype I] [Nonempty I] (x v : I → ℝ),
    (∀ i, 0 < x i) →
    (speed x v = 0 ↔ ∃ c : ℝ, ∀ i, v i = c*x i) ∧
    (∀ a b : ℝ, 0 < a →
      speed (fun i => a*x i) (fun i => a*v i+b*x i) = speed x v) := by
  sorry

end OMA.S_mo_350647
