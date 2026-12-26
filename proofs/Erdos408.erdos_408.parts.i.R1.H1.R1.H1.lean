import OMAReductions.R_Erdos408_erdos_408_parts_i_R1_H1_R1

private lemma half_totient (n : ℕ) (he : Even n) : 2 * n.totient ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · simp [hz]
    obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp he
    rcases Nat.even_or_odd m with hm | hm
    · rw [Nat.totient_two_mul_of_even hm]
      exact Nat.mul_le_mul_left 2 (ih m (by omega) hm)
    · rw [Nat.totient_two_mul_of_odd hm]
      exact Nat.mul_le_mul_left 2 (Nat.totient_le m)

private lemma even_steps (n : ℕ) (hp : 0 < n) (he : Even n) :
    ∃ k : ℕ, Nat.totient^[k] n = 1 ∧ 2 ^ k ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hd := even_iff_two_dvd.mp he
    by_cases hn : n = 2
    · subst n
      exact ⟨1, Nat.totient_two, le_rfl⟩
    have ht : 2 < n := by omega
    obtain ⟨k, hk, hb⟩ := ih n.totient (Nat.totient_lt n (by omega))
      (Nat.totient_pos.mpr hp) (Nat.totient_even ht)
    refine ⟨k + 1, by rw [Function.iterate_succ_apply, hk], ?_⟩
    rw [pow_succ, mul_comm]
    exact (Nat.mul_le_mul_left 2 hb).trans (half_totient n he)

theorem OMA.solution : OMA.R_Erdos408_erdos_408_parts_i_R1_H1_R1.H1 := by
  intro n
  by_cases hn : n ≤ 2
  · interval_cases n <;> norm_num [Erdos408.f_two]
    all_goals
      rw [← one_div]
      apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
      linarith [Real.log_two_gt_d9]
  obtain ⟨k, hk, hb⟩ := even_steps n.totient (Nat.totient_pos.mpr (by omega))
    (Nat.totient_even (by omega))
  have hf : Erdos408.f n ≤ k + 1 := by
    unfold Erdos408.f
    exact Nat.sInf_le ⟨by omega, by rw [Function.iterate_succ_apply, hk]⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ k)
    (show (2 : ℝ) ^ k ≤ n by exact_mod_cast hb.trans (Nat.totient_le n))
  rw [Real.log_pow] at hl
  apply (div_le_iff₀ (Real.log_pos (by linarith : (1 : ℝ) < n))).mpr
  have hf' : (Erdos408.f n : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hf
  nlinarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) hn', Nat.cast_nonneg (α := ℝ) k]
