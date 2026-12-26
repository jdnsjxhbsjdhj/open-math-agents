import OMAReductions.R_oeis_a210245_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a210245_R1_H2_R1.H1 := by
  intro q hq j hj
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hat_pos : 0 < Real.arctan (Real.pi / Real.log 2) :=
    Real.arctan_pos.mpr (div_pos hpi hlog2)
  have hat_lt : Real.arctan (Real.pi / Real.log 2) < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two _
  set A : ℝ := 2 * Real.arctan (Real.pi / Real.log 2) / Real.pi
  have hA_pos : 0 < A := div_pos (by linarith) hpi
  have hA_lt1 : A < 1 := (div_lt_one hpi).mpr (by linarith)
  have hq2 : 2 ≤ q := by omega
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqA_pos : 0 < (q : ℝ) * A := mul_pos hqR_pos hA_pos
  have hqA_lt : (q : ℝ) * A < (q : ℝ) := by nlinarith
  have hpow : 3 * (3 / 8 : ℝ) ^ q ≤ 1 := by
    have h1 : (3 / 8 : ℝ) ^ q ≤ (3 / 8 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hq2
    linarith [show (3 : ℝ) * (3 / 8 : ℝ) ^ 2 ≤ 1 by norm_num]
  rcases hj with hj_neg | hj_hi
  · have hj1 : j ≤ -1 := by omega
    have hjR : (j : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hj1
    have hdiff : 1 ≤ (q : ℝ) * A - (2 * (j : ℝ) + 1) := by linarith
    exact hpow.trans (hdiff.trans (le_abs_self _))
  · have hjR : (q : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast hj_hi
    have hdiff : 1 ≤ -((q : ℝ) * A - (2 * (j : ℝ) + 1)) := by linarith
    exact hpow.trans (hdiff.trans (neg_le_abs _))
