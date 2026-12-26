import OMAReductions.R_oeis_a362527_R2_H2_R1

-- Step oeis-a362527.R2.H2.R1.H1
-- Credit: @qwe75983

-- A coarse count suffices. Both logarithms in Chebyshev's bound are at most 12 log 2.
private theorem enough_primes : 302 ≤ Nat.primeCounting 4000 := by
  have lower : (302 : ℝ) ≤ Nat.primeCounting 4000 := by
    refine le_trans ?_ (Chebyshev.pi_ge 4000)
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 4001)
      (by norm_num : (4001 : ℝ) ≤ 2 ^ 12)
    rw [Real.log_pow] at hlog
    have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 4000)
      (by norm_num : (4000 : ℝ) ≤ 4001)
    norm_num at hlog ⊢
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  exact_mod_cast lower

theorem OMA.solution : OMA.R_oeis_a362527_R2_H2_R1.H1 := by
  intro k s hk he hgap
  have hc : 302 ≤ Nat.count Nat.Prime 4001 := enough_primes
  have upper : Nat.nth Nat.Prime (k + 1) < 4001 := Nat.nth_lt_of_lt_count (by omega)
  -- A gap larger than 2048 below 4001 would straddle the prime 2039.
  have lower : 2039 < Nat.nth Nat.Prime (k + 1) := by omega
  have := Nat.le_nth_of_lt_nth_succ lower (by norm_num : Nat.Prime 2039)
  omega
