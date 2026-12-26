import Mathlib

/-! MathOverflow 469624: a smooth structure on an orbit space M/G is given by the invariant smooth
functions. Scope: linear actions of a FINITE group on a Hausdorff locally convex real space (so
Frechet spaces are included). Invariant functions of the form smooth function of finitely many
continuous linear functionals separate distinct orbits. Compact or tame Frechet Lie groups, slices
and the stratification itself are not treated. -/

namespace OMA.S_mo_469624

theorem main : ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T1Space E]
    (G : Type) [Group G] [Finite G] (ρ : G →* (E →L[ℝ] E)) (x y : E),
    (∀ g, ρ g y ≠ x) →
    ∃ (J : Type) (_ : Fintype J) (L : E →L[ℝ] (J → ℝ)) (φ : (J → ℝ) → ℝ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧
      (∀ (g : G) (z : E), φ (L (ρ g z)) = φ (L z)) ∧
      (∀ z, 0 ≤ φ (L z)) ∧ φ (L y) = 0 ∧ 0 < φ (L x) := by
  sorry

end OMA.S_mo_469624
