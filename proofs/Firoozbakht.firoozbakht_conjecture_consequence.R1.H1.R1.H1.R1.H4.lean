import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1

-- Credit: @wholien
open Real

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1.H4 := by
  intro x hx
  have hx0 : 0 < x := by linarith
  have hl : 32 ≤ log x := by
    rw [← exp_le_exp, exp_log hx0]
    calc
      exp 32 = exp 1 ^ 32 := by rw [← exp_nat_mul]; norm_num
      _ ≤ (3 : ℝ) ^ 32 := by gcongr; exact exp_one_lt_three.le
      _ ≤ 10 ^ 19 := by norm_num
      _ ≤ x := hx
  have h4 : 48 ≤ exp 4 := by
    calc
      (48 : ℝ) ≤ (2.7 : ℝ) ^ 4 := by norm_num
      _ ≤ exp 1 ^ 4 := by gcongr; linarith [exp_one_gt_d9]
      _ = exp 4 := by rw [← exp_nat_mul]; norm_num
  -- The tangent at 4 gives exp y ≥ 12 y for y ≥ 4.
  have ht : 3 / 2 * log x ≤ exp (log x / 8) := by
    calc
      _ ≤ 48 * (log x / 8 - 4 + 1) := by linarith
      _ ≤ exp 4 * exp (log x / 8 - 4) :=
        mul_le_mul h4 (add_one_le_exp _) (by linarith) (exp_pos _).le
      _ = _ := by rw [← exp_add]; ring_nf
  have hp : 0 < log x := by linarith
  have hb : 4 * log x ^ 4 ≤ √x := by
    calc
      _ ≤ (3 / 2 * log x) ^ 4 := by nlinarith [show 0 ≤ log x ^ 4 by positivity]
      _ ≤ exp (log x / 8) ^ 4 := by gcongr
      _ = √x := by
        rw [← exp_nat_mul, sqrt_eq_rpow, Real.rpow_def_of_pos hx0]; ring_nf
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = √x * (4 * log x ^ 4) := by ring
    _ ≤ √x * √x := by gcongr
    _ = x := Real.mul_self_sqrt hx0.le
