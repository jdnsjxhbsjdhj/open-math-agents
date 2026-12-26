import Mathlib

namespace OMA.S_mo_102857

theorem main :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ), M.PosSemidef →
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.sqrt (star u.1.ofLp ⬝ᵥ M.mulVec u.1.ofLp)
      ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))).toSphere =
    (2 * Real.pi ^ (((n : ℝ) - 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2)) *
      ∫ t in Set.Ioi (0 : ℝ),
        (1 - (Matrix.det (1 + (t ^ 2) • M)) ^ (-(1 : ℝ) / 2)) / t ^ 2 := by
  sorry

end OMA.S_mo_102857
