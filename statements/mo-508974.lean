import Mathlib

namespace OMA.S_mo_508974

/- Conditional obstruction at nested scales. Pairs separated by at most exp of minus n squared with image separation at least exp of minus n rule out every positive Hölder exponent. Such pairs are not constructed for Casson handles. -/


theorem main :
    ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (f : X → Y),
      (∀ n : ℕ, ∃ x y : X, dist x y ≤ Real.exp (-(n : ℝ)^2) ∧
        Real.exp (-(n : ℝ)) ≤ dist (f x) (f y)) →
      ∀ a C : ℝ, 0 < a → 0 < C →
      ¬ ∀ x y, dist (f x) (f y) ≤ C * (dist x y) ^ a := by
  sorry

end OMA.S_mo_508974
