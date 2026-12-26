import OMAReductions.R_oeis_a078444_R2
import Mathlib

/-!
# Step `oeis-a078444.R2.H2`

With `x = √a`, `y = √b`: `(a + b)/2 - √(ab) = (y - x)^2 / 2`, and `0 ≤ y - x < 1`.
-/

theorem OMA.solution : OMA.R_oeis_a078444_R2.H2 := by
  intro a b ha hab h
  rw [Real.sqrt_mul ha.le, gt_iff_lt]
  nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt (ha.le.trans hab),
    Real.sqrt_nonneg a, Real.sqrt_le_sqrt hab]
