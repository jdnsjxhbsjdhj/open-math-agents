import OMAStatements.S_oeis_a052952

/-! Proof of Wolfdieter Lang's complex Fibonacci floor conjecture.
The two terms in the numerator have moduli φ^m and exp(-πm)φ^(-m).
The triangle inequalities put the desired norm strictly between the two
real Binet bounds. One of those is a Fibonacci number, and their distance
is less than one. -/

open OMA.S_oeis_a052952 Real

theorem OMA.solution : type_of% @OMA.S_oeis_a052952.main := by
  intro n
  rw [show (n:ℂ)+2 = ((n+2:ℕ):ℂ) by push_cast; rfl]
  let m := n+2
  have hm : 0 < m := by unfold m; omega
  let z : ℂ := (1+Complex.I)*(m:ℂ)
  let a := Complex.exp ((log goldenRatio:ℂ)*z)
  let b := Complex.exp (Complex.I*π*z)*Complex.exp (-(log goldenRatio:ℂ)*z)
  have x : ‖a‖=goldenRatio^m := by
    simp [a,z,Complex.norm_exp,Complex.mul_re,mul_comm (log goldenRatio),exp_nat_mul,
      exp_log goldenRatio_pos]
  have y : ‖b‖ < goldenRatio⁻¹^m := by
    have h : exp (-π*m) < 1 := by simp [pi_pos,hm]
    rw [inv_pow]
    simpa [b,z,Complex.norm_exp,Complex.mul_re, Complex.mul_im,
      mul_comm (log goldenRatio),exp_neg,exp_nat_mul,exp_log goldenRatio_pos] using
        mul_lt_of_lt_one_left (show 0 < (goldenRatio^m)⁻¹ by positivity) h
  have t : 2 < √5 := lt_sqrt_of_sq_lt (by norm_num)
  have w := pow_le_one₀ (n:=m) (inv_pos.mpr goldenRatio_pos).le (inv_lt_one_of_one_lt₀ one_lt_goldenRatio).le
  change ⌊‖(a-b)/(2*(goldenRatio:ℂ)-1)‖⌋ = _
  rw [show (2*(goldenRatio:ℂ)-1)=(√5:ℝ) by push_cast; ring,norm_div,Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _),Int.floor_eq_iff]
  simp only [Int.cast_sub, Int.cast_natCast]
  rw [coe_fib_eq,show goldenConj = -goldenRatio⁻¹ by rw [inv_goldenRatio,neg_neg],
    neg_pow,neg_one_pow_eq_pow_mod_two,Nat.add_mod_right]
  have low := norm_sub_norm_le a b
  have high := norm_sub_le a b
  unfold m at *
  generalize goldenRatio⁻¹ ^ (n+2) = q at *
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;>
    simp only [h,pow_zero,pow_one,one_mul,neg_one_mul,sub_neg_eq_add,Nat.cast_one,Nat.cast_zero] <;>
    constructor <;> field_simp <;> linarith
