import Mathlib

/- Continuity of a family of finite dimensional solution spaces, the functional analytic core of
   the continuous dependence of holomorphic one forms on a Kahler complex structure. Assume the
   dimension is constant (Hodge theory), the incidence relation is closed (the defining equations
   are closed conditions) and local solutions of norm at most one lie in one compact set (elliptic
   estimates). Then the unit balls of nearby spaces are uniformly close in both directions. These
   three inputs are hypotheses here and are not derived from Kahler geometry. -/
namespace OMA.S_mo_407721

theorem main : ∀ (T E : Type) [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (W : T → Submodule ℂ E) (d : ℕ),
    (∀ t, FiniteDimensional ℂ (W t)) →
    (∀ t, Module.finrank ℂ (W t) = d) →
    IsClosed {p : T × E | p.2 ∈ W p.1} →
    (∀ t₀, ∃ U ∈ nhds t₀, ∃ K : Set E, IsCompact K ∧
      ∀ t ∈ U, ∀ w ∈ W t, ‖w‖ ≤ 1 → w ∈ K) →
    ∀ (t₀ : T) (ε : ℝ), 0 < ε → ∀ᶠ t in nhds t₀,
      (∀ w ∈ W t, ‖w‖ ≤ 1 → ∃ v ∈ W t₀, ‖w - v‖ < ε) ∧
      (∀ v ∈ W t₀, ‖v‖ ≤ 1 → ∃ w ∈ W t, ‖v - w‖ < ε) := by
  sorry

end OMA.S_mo_407721
