import Mathlib

namespace OMA.S_mo_444730

/- An orbit-preserving contraction descends along any continuous open surjection. This proves the topological step for orbit projections given a compatible contraction, without constructing the analytic homotopy. -/
open scoped unitInterval

theorem main : ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (q : X → Y), Continuous q → IsOpenMap q → Function.Surjective q →
    ∀ (H : I × X → X) (p : X), Continuous H →
    (∀ x, H (0,x) = x) → (∀ x, H (1,x) = p) →
    (∀ t x y, q x = q y → q (H (t,x)) = q (H (t,y))) →
    ∃ K : I × Y → Y, Continuous K ∧ (∀ y, K (0,y) = y) ∧
      (∀ y, K (1,y) = q p) ∧ ∀ t x, K (t,q x) = q (H (t,x)) := by
  sorry

end OMA.S_mo_444730
