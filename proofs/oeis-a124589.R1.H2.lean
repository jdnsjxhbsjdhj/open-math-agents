import OMAReductions.R_oeis_a124589_R1

-- Step oeis-a124589.R1.H2
-- Credit: @qwe75983

-- Work below a power of two so that both logarithms have the same simple upper bound.
private theorem index_lower_bound : 1000 ≤ Nat.count Nat.Prime 16451 := by
  suffices h : 1000 ≤ Nat.primeCounting 16383 from
    h.trans (Nat.count_monotone Nat.Prime (by decide : 16384 ≤ 16451))
  have lower : (1000 : ℝ) ≤ Nat.primeCounting 16383 := by
    refine le_trans ?_ (Chebyshev.pi_ge 16383)
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 16383)
      (by norm_num : (16383 : ℝ) ≤ 2 ^ 14)
    rw [Real.log_pow] at hlog
    rw [show ((16383 : ℕ) : ℝ) + 1 = 2 ^ 14 by norm_num, Real.log_pow]
    norm_num at hlog ⊢
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  exact_mod_cast lower

theorem OMA.solution : OMA.R_oeis_a124589_R1.H2 := by
  intro M _ hM
  have hp : Nat.Prime 16451 := by norm_num
  have hq : Nat.Prime 16453 := by norm_num
  have hc : Nat.count Nat.Prime 16453 = Nat.count Nat.Prime 16451 + 1 := by
    change Nat.count Nat.Prime (16451 + 1 + 1) = _
    rw [Nat.count_succ, if_neg (by norm_num : ¬ Nat.Prime (16451 + 1)), Nat.add_zero,
      Nat.count_succ, if_pos hp]
  refine ⟨Nat.count Nat.Prime 16451, hM.trans_le index_lower_bound, Or.inl ?_⟩
  rw [Nat.nth_count hp, ← hc, Nat.nth_count hq]
  decide
