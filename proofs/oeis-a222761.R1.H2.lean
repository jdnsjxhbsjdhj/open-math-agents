import OMAReductions.R_oeis_a222761_R1

-- Step oeis-a222761.R1.H2
-- Credit: @meat-daemon-404
-- Source: J. C. Lagarias, Lemma 3.1, https://arxiv.org/pdf/math/0008177#page=6
-- This is the comparison for k ≥ 5041 needed by the reduction.

open Real OMA.S_oeis_a222761

theorem OMA.solution : OMA.R_oeis_a222761_R1.H2 := by
  intro k hk
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
  have hk0 : (0 : ℝ) < k := by linarith
  have hlog : 1 < log k := (lt_log_iff_exp_lt hk0).2 (exp_one_lt_three.trans_le hk3)
  have hsum : (harmonic k : ℝ) = harmonicR k := by
    simp [harmonic, harmonicR, one_div]
  have hγ := eulerMascheroniConstant_lt_eulerMascheroniSeq' k
  rw [eulerMascheroniSeq', if_neg (show k ≠ 0 by omega), hsum] at hγ
  have hH : log k ≤ harmonicR k := by linarith [one_half_lt_eulerMascheroniConstant]
  have he : exp eulerMascheroniConstant * k ≤ exp (harmonicR k) := by
    have h := exp_le_exp.mpr (show eulerMascheroniConstant + log k ≤ harmonicR k by linarith)
    rwa [exp_add, exp_log hk0] at h
  exact mul_le_mul he (log_le_log (by linarith) hH) (log_nonneg hlog.le) (exp_pos _).le
