import Mathlib

namespace OMA.S_mo_218409

-- Strong local deformation retraction for product pairs with a normed real vector space as normal factor. Applies in product coordinates, with no triangulation claim for singular pairs.

theorem main : ∀ (X E : Type) [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : X) (U : Set (X × E)), IsOpen U → (x, (0 : E)) ∈ U →
    ∃ V : Set (X × E), IsOpen V ∧ (x, (0 : E)) ∈ V ∧ V ⊆ U ∧
      ∃ H : ℝ × (X × E) → X × E, Continuous H ∧
        (∀ z ∈ V, H (0,z) = z ∧ (H (1,z)).2 = 0) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ V, H (t,z) ∈ V ∧
          (z.2 = 0 → H (t,z) = z)) := by
  sorry

end OMA.S_mo_218409
