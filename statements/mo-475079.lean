import Mathlib

namespace OMA.S_mo_475079

theorem main : (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (ι : Type) [Finite ι]
      (W : ι → Submodule ℝ E), (∀ i, Module.finrank ℝ (W i) + 3 ≤ Module.finrank ℝ E) →
      SimplyConnectedSpace {x : E // ∀ i, x ∉ W i}) ∧
    ∀ (r k : ℕ), 3 ≤ k → SimplyConnectedSpace {x : Fin r → Fin k → ℝ // Function.Injective x} := by
  sorry

end OMA.S_mo_475079
