import Mathlib

namespace OMA.S_mo_294414

/- On the standard symplectic plane a shear preserves the area form but cannot preserve any positive definite quadratic metric. This rules out a metric natural under all linear symplectomorphisms. It leaves curvature conditions and metrics with additional choices open. -/
def area (u v : ℝ × ℝ) := u.1 * v.2 - u.2 * v.1

def shear (u : ℝ × ℝ) : ℝ × ℝ := (u.1 + u.2, u.2)

def metricSq (a b c : ℝ) (u : ℝ × ℝ) :=
  a * u.1 ^ 2 + 2 * b * u.1 * u.2 + c * u.2 ^ 2

theorem main : ∀ a b c : ℝ,
    (∀ u : ℝ × ℝ, u ≠ 0 → 0 < metricSq a b c u) →
    Function.Bijective shear ∧ (∀ u v, area (shear u) (shear v) = area u v) ∧
    ∃ u, metricSq a b c (shear u) ≠ metricSq a b c u := by sorry

end OMA.S_mo_294414
