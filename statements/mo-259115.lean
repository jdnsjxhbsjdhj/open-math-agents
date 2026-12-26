import Mathlib

/- In a three dimensional topological field theory the number attached to the three sphere is recovered from the modular category attached to the circle as the vacuum entry of the S matrix, and that entry equals the inverse of the total quantum dimension, the square root of the sum of the squares of the quantum dimensions of the simple objects. This is checked here for the SU(2) Chern Simons theory at every level k: the simple objects are indexed by j from 0 to k, the quantum dimension of j is sin(pi (j + 1) / (k + 2)) / sin(pi / (k + 2)), and the value sqrt(2 / (k + 2)) sin(pi / (k + 2)) found by Witten for the three sphere is exactly one over the total quantum dimension. Scope: this is the numerical identity for SU(2) only; the categorical gluing argument and other gauge groups are not formalised. -/
namespace OMA.S_mo_259115

theorem main : ∀ (k : ℕ),
    Real.sqrt (2 / ((k : ℝ) + 2)) * Real.sin (Real.pi / ((k : ℝ) + 2))
      = 1 / Real.sqrt (∑ j ∈ Finset.range (k + 1),
          (Real.sin (Real.pi * ((j : ℝ) + 1) / ((k : ℝ) + 2))
            / Real.sin (Real.pi / ((k : ℝ) + 2))) ^ 2) := by
  sorry

end OMA.S_mo_259115
