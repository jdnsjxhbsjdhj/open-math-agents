import Mathlib

/-!
# Research directions related to the Hilbert-Smith conjecture

Source: https://mathoverflow.net/questions/459658/research-directions-related-to-the-hilbert-smith-conjecture
Credit: @SirMacke

The post states the Hilbert-Smith conjecture as: for every prime `p` there is no faithful continuous
action of the group `A_p` of `p`-adic integers on any connected topological `n`-manifold. It notes that
the conjecture is open for all dimensions `n > 3`. The theorem below is this conjecture, for every
prime `p` and every dimension `n`, as in the post.

Conventions.
* `A_p` is the additive topological group `ℤ_[p]`, so the action is written additively (`AddAction`).
* A topological `n`-manifold is a Hausdorff second countable space with an atlas of charts in
  `EuclideanSpace ℝ (Fin n)`. No smooth structure is assumed and the manifold need not be compact.
* `ContinuousVAdd` says that the action map `ℤ_[p] × M → M` is jointly continuous.
* `FaithfulVAdd` says that two elements of `ℤ_[p]` with the same action on `M` are equal. For a group
  action this is the same as: only the identity element acts as the identity map.

The post also asks, without a precise claim, for research directions around the conjecture. That part is
not a mathematical statement and is not encoded.
-/

namespace OMA.S_mo_459658

/-- **Hilbert-Smith conjecture**, `p`-adic form: the `p`-adic integers have no faithful continuous
action on a connected topological manifold. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ConnectedSpace M]
    [AddAction ℤ_[p] M] [ContinuousVAdd ℤ_[p] M], ¬ FaithfulVAdd ℤ_[p] M := by
  sorry

end OMA.S_mo_459658
