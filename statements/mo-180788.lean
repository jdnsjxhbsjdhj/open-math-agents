import Mathlib

namespace OMA.S_mo_180788

/- Liouville obstruction for divisor complements containing an entire curve. Given an entire lift through a proposed bounded domain in complex coordinate space, the projected curve is constant. This excludes a bounded realization for affine space with the identity cover. Holomorphic lifting and classification are outside scope. -/

theorem main :
    ∀ (ι X : Type) (U : Set (ι → ℂ)) (π : U → X) (f : ℂ → U),
      (∀ i, ∃ C : ℝ, ∀ u : U, ‖u.val i‖ ≤ C) →
      (∀ i, Differentiable ℂ (fun z => (f z).val i)) →
      ∀ z w, π (f z) = π (f w) := by
  sorry

end OMA.S_mo_180788
