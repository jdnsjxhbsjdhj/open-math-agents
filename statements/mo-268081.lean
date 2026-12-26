import Mathlib

namespace OMA.S_mo_268081

open Filter Topology Polynomial MeasureTheory Laplacian
open scoped ContDiff

/-- 射影曲线 Y^m Z = X^(m+1) 的齐次方程与梯度非零条件。 -/
def regular (m : ℕ) (x y z : ℂ) : Prop :=
  y ^ m * z = x ^ (m + 1) ∧
    (-(m + 1 : ℂ) * x ^ m ≠ 0 ∨ (m : ℂ) * y ^ (m - 1) * z ≠ 0 ∨ y ^ m ≠ 0)

/-- Fubini–Study 势为这个函数的对数。 -/
noncomputable def fsSum (x y z : ℂ) : ℝ := ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2

/-- O(2) 的平方范数。仅在 Y ≠ 0 时取值，尖点处的值不参与曲率计算。 -/
noncomputable def sqNorm (x y z v : ℂ) : ℝ :=
  ‖v‖ ^ 2 / (‖y‖ ^ 2 * fsSum x y z)

/-- 非正规射影尖点曲线上的秩一例子。用任意局部全纯提升和标架写出
光滑部分的曲率等式，并在参数 t 下验证尖点处的发散和对数可积性。 -/
theorem main :
    ∀ m : ℕ, 2 ≤ m →
    (∀ x y : ℂ, y ^ m = x ^ (m + 1) ↔ ∃ t : ℂ, x = t ^ m ∧ y = t ^ (m + 1)) ∧
    ¬ IsIntegrallyClosed (Algebra.adjoin ℂ ({X ^ m, X ^ (m + 1)} : Set ℂ[X])) ∧
    (∀ x y z : ℂ, y ^ m * z = x ^ (m + 1) → (regular m x y z ↔ y ≠ 0)) ∧
    (∀ a x y z v : ℂ, a ≠ 0 →
      sqNorm (a * x) (a * y) (a * z) (a ^ 2 * v) = sqNorm x y z v) ∧
    (∀ (x y z v : ℂ → ℂ) (p : ℂ),
      AnalyticAt ℂ x p → AnalyticAt ℂ y p → AnalyticAt ℂ z p → AnalyticAt ℂ v p →
      regular m (x p) (y p) (z p) → v p ≠ 0 →
      0 < sqNorm (x p) (y p) (z p) (v p) ∧
      ContDiffAt ℝ ∞ (fun t => sqNorm (x t) (y t) (z t) (v t)) p ∧
      Δ (fun t => -Real.log (sqNorm (x t) (y t) (z t) (v t))) p =
        Δ (fun t => Real.log (fsSum (x t) (y t) (z t))) p) ∧
    Tendsto (fun t : ℂ => sqNorm (t ^ m) (t ^ (m + 1)) 1 1) (𝓝[≠] 0) atTop ∧
    IntegrableOn (fun t : ℂ => Real.log (sqNorm (t ^ m) (t ^ (m + 1)) 1 1))
      (Metric.ball 0 1) volume := by sorry

end OMA.S_mo_268081
