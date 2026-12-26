import OMAReductions.R_Erdos138_erdos_138_variants_upper_R2_H2_R1_H2_R1

open Finset

-- The sum of |v| + v counts positive mass twice. Without a witness
-- its total is bounded by 4γH, even if some cells have size zero.
theorem OMA.solution : OMA.R_Erdos138_erdos_138_variants_upper_R2_H2_R1_H2_R1.H2 := by
  intro c m v H L γ hH hg hz hm hv hs hbig
  by_contra! bad
  have point (i : Fin c) : |v i| + v i ≤
      2 * (if (m i : ℝ) < L then (m i : ℝ) else 0) + (2 * γ) * (m i : ℝ) := by
    have h0 : 0 ≤ γ * (m i : ℝ) := by positivity
    have hm0 : 0 ≤ (m i : ℝ) := by positivity
    by_cases hsign : 0 ≤ v i
    · rw [abs_of_nonneg hsign]
      split
      · linarith [hv i]
      · next hn => linarith [bad i (le_of_not_gt hn)]
    · rw [abs_of_neg (not_le.mp hsign)]
      split <;> linarith
  have h := sum_le_sum (s := univ) (fun i _ => point i)
  rw [sum_add_distrib, hz, sum_add_distrib, ← mul_sum, ← mul_sum] at h
  linarith [mul_le_mul_of_nonneg_left hm hg.le, mul_pos hg hH]

