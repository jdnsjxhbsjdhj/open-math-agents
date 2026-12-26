import Mathlib

namespace OMA.S_mo_432765

/- Topological Nakayama argument for inverse-limit coefficients. Over a compact scalar ring, finitely many representatives modulo p generate algebraically if powers of p shrink the entire module into every zero neighbourhood. This covers the module step for p-adic towers under those hypotheses. Finiteness of the residue quotient for a given Galois cohomology group is not deduced. -/
theorem main : ∀ (R M : Type) [CommRing R] [TopologicalSpace R] [CompactSpace R]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [T2Space M]
    [IsTopologicalAddGroup M] [ContinuousSMul R M] (p : R)
    (ι : Type) [Fintype ι] (v : ι → M),
    (∀ x : M, ∃ i y, x = v i + p • y) →
    (∀ U : Set M, IsOpen U → (0 : M) ∈ U → ∃ n : ℕ, ∀ y : M, p^n • y ∈ U) →
    Submodule.span R (Set.range v) = ⊤ := by
  sorry

end OMA.S_mo_432765
