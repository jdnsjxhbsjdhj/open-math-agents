import OMAReductions.R_oeis_a023393_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a023393_R1_H2_R1.H1 := by
  intro m c hsep i j hi hj
  by_contra hij
  have h2 : (2 : ℝ) ≤ dist (c i) (c j) := hsep i j hij
  have htri : dist (c i) (c j) ≤ ‖c i‖ + ‖c j‖ := by
    rw [dist_eq_norm]
    exact norm_sub_le (c i) (c j)
  linarith
