import Mathlib

namespace OMA.S_mo_501721

open Topology

/- The nodal cubic, parametrised by the affine line. -/
def F (t : ℂ) : ℂ × ℂ := (t ^ 2 - 1, t * (t ^ 2 - 1))

theorem main :
    ((∀ t : ℂ, HasDerivAt F (2 * t, 3 * t ^ 2 - 1) t ∧ (2 * t, 3 * t ^ 2 - 1) ≠ (0 : ℂ × ℂ)) ∧
      Set.range F = {p : ℂ × ℂ | p.2 ^ 2 = p.1 ^ 2 * (p.1 + 1)} ∧
      (∀ s t : ℂ, F s = F t ↔ s = t ∨ (s = 1 ∧ t = -1) ∨ (s = -1 ∧ t = 1)) ∧
      LinearIndependent ℂ ![((2 : ℂ), (2 : ℂ)), ((-2 : ℂ), (2 : ℂ))]) ∧
    (∀ (X Z : Type) [TopologicalSpace X] [TopologicalSpace Z] (G : X → Z),
      IsClosedMap G → ∀ p : X, (∀ q : X, G q = G p → q = p) →
        ∀ U ∈ 𝓝 p, ∃ W ∈ 𝓝 (G p), W ∩ Set.range G ⊆ G '' U) := by
  sorry

end OMA.S_mo_501721
