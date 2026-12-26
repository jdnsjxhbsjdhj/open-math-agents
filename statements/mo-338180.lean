import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Topology.MetricSpace.GromovHausdorff

/-!
# Smooth approximation of closed Alexandrov surfaces

asv, MathOverflow 338180
https://mathoverflow.net/questions/338180

The input is a closed topological surface with Alexandrov curvature at least
−1. The approximating smooth metrics live on one smooth atlas of that same
surface and have Gaussian curvature at least −100. No orientation is assumed.

We use the four-point comparison criterion for geodesic spaces. On a complete
smooth Riemannian surface the same criterion is equivalent to the corresponding
Gaussian curvature bound. See Richard, Appendix A, and Itoh, Rouyer and Vîlcu,
Lemmas 2.3 and 2.4, for the approximation result.
https://numdam.org/item/10.24033/asens.2356.pdf
https://arxiv.org/abs/1308.3862

Formalized by Codex for Alienchisel.
-/

open scoped ContDiff Manifold Topology
open Bundle Filter GromovHausdorff Manifold

namespace OMA.S_mo_338180

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The angle at p in the comparison triangle of curvature −a², for a > 0. -/
noncomputable def comparisonAngle {M : Type*} (d : MetricSpace M) (a : ℝ)
    (p x y : M) : ℝ :=
  Real.arccos ((Real.cosh (a * d.dist p x) * Real.cosh (a * d.dist p y) -
    Real.cosh (a * d.dist x y)) /
    (Real.sinh (a * d.dist p x) * Real.sinh (a * d.dist p y)))

/-- A geodesic metric with Alexandrov curvature at least −a², for a > 0. -/
def HasLowerBound {M : Type*} (d : MetricSpace M) (a : ℝ) : Prop :=
  (∀ x y : M, ∃ γ : ℝ → M, γ 0 = x ∧ γ (d.dist x y) = y ∧
    ∀ s ∈ Set.Icc 0 (d.dist x y), ∀ t ∈ Set.Icc 0 (d.dist x y),
      d.dist (γ s) (γ t) = |s - t|) ∧
  ∀ p x y z : M, p ≠ x → p ≠ y → p ≠ z →
    comparisonAngle d a p x y + comparisonAngle d a p y z +
      comparisonAngle d a p z x ≤ 2 * Real.pi

def IsSmoothDistance {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold (𝓘(ℝ, Plane)) ∞ M] (d : MetricSpace M) : Prop :=
  ∃ g : ContMDiffRiemannianMetric (𝓘(ℝ, Plane)) ∞ Plane
      (fun x : M ↦ TangentSpace (𝓘(ℝ, Plane)) x),
    letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓘(ℝ, Plane)) x) :=
      ⟨g.toRiemannianMetric⟩
    ∀ x y : M, ENNReal.ofReal (d.dist x y) = riemannianEDist (𝓘(ℝ, Plane)) x y

theorem main : ∀ (M : Type*) [d : MetricSpace M] [Nonempty M] [CompactSpace M]
    [ChartedSpace Plane M], HasLowerBound d 1 →
  ∃ atlas : ChartedSpace Plane M,
    letI := atlas
    ∃ smooth : IsManifold (𝓘(ℝ, Plane)) ∞ M,
      letI := smooth
      ∃ (g : ℕ → MetricSpace M)
        (hc : ∀ i, @CompactSpace M (g i).toUniformSpace.toTopologicalSpace),
        (∀ i, (g i).toUniformSpace.toTopologicalSpace = d.toUniformSpace.toTopologicalSpace ∧
          IsSmoothDistance (g i) ∧ HasLowerBound (g i) 10) ∧
        Tendsto (fun i ↦ @ghDist M M (g i) _ (hc i) d _ _) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_338180
