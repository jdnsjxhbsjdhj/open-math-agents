import OMAReductions.R_mse_5049175_R1_H2_R2

-- Step mse-5049175.R1.H2.R2.H1: hypothesis H1 of reduction mse-5049175.R1.H2.R2
-- Credit: @derek1403
-- f n evaluates to 1 at x = 1: B(2) - B(0) = (n + 1) * (1 + 0^n) = n + 1 for n >= 1,
-- by bernoulli_eval_one_add applied twice. So f n is not the zero polynomial.

open Polynomial in
theorem OMA.solution : OMA.R_mse_5049175_R1_H2_R2.H1 := by
  unfold OMA.R_mse_5049175_R1_H2_R2.H1
  intro n hn h
  have hv := congrArg (Polynomial.eval (1 : ℚ)) h
  unfold OMA.S_mse_5049175.f at hv
  simp only [eval_smul, eval_sub, eval_comp, eval_add, eval_X, eval_one, eval_C, smul_eq_mul,
    eval_zero] at hv
  have e1 : (Polynomial.bernoulli (n + 1)).eval (1 + 1 : ℚ) =
      (Polynomial.bernoulli (n + 1)).eval 1 + ((n : ℚ) + 1) := by
    rw [Polynomial.bernoulli_eval_one_add]; push_cast; simp
  have e0 : (Polynomial.bernoulli (n + 1)).eval (1 : ℚ) = (Polynomial.bernoulli (n + 1)).eval 0 := by
    have := Polynomial.bernoulli_eval_one_add (n + 1) 0
    rw [add_zero] at this
    rw [this, Nat.add_sub_cancel, zero_pow (by omega), mul_zero, add_zero]
  rw [e1, e0] at hv
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp at hv
  simp_all
