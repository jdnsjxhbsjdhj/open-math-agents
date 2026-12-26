import OMAReductions.R_oeis_a006512_R1_H2_R1
import Mathlib

open Finset Real

theorem OMA.solution : OMA.R_oeis_a006512_R1_H2_R1.H1 := by
  intro N w hN1 hw
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn_gt : N < n := (Finset.mem_Ioc.mp hn).1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog1 : log (N : ℝ) ≤ log (n : ℝ) :=
    Real.log_le_log hN_pos (by exact_mod_cast hn_gt.le)
  have hlog2 : log (N : ℝ) ≤ log ((n + 2 : ℕ) : ℝ) :=
    Real.log_le_log hN_pos (by exact_mod_cast (show N ≤ n + 2 by omega))
  have hterm1 : (if n.Prime then (1 : ℝ) else 0) * log (N : ℝ) ≤
      (if n.Prime then log (n : ℝ) else 0) := by
    split_ifs <;> linarith
  have hterm2 : (if (n + 2).Prime then (1 : ℝ) else 0) * log (N : ℝ) ≤
      (if (n + 2).Prime then log ((n + 2 : ℕ) : ℝ) else 0) := by
    split_ifs <;> linarith
  have hwn : 0 ≤ w n := hw n hn
  calc
    (((if n.Prime then (1 : ℝ) else 0) + (if (n + 2).Prime then (1 : ℝ) else 0)) * w n) *
        log (N : ℝ)
      = ((if n.Prime then (1 : ℝ) else 0) * log (N : ℝ) +
          (if (n + 2).Prime then (1 : ℝ) else 0) * log (N : ℝ)) * w n := by ring
    _ ≤ ((if n.Prime then log (n : ℝ) else 0) +
          (if (n + 2).Prime then log ((n + 2 : ℕ) : ℝ) else 0)) * w n :=
        mul_le_mul_of_nonneg_right (add_le_add hterm1 hterm2) hwn
