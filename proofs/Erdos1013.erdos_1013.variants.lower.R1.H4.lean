import OMAReductions.R_Erdos1013_erdos_1013_variants_lower_R1

open Real
/-! Take δ = ε / 2. If ε ≥ 1/2 the left side is nonpositive. Otherwise n ≥ 2 (for n ≤ 1
the bound on k is 0), and squaring gives k^2 log n ≤ (2 + δ)^2 n. Then
n ≥ k^2 log 2 / (2 + δ)^2, hence log n ≥ 2 log k - c₀ ≥ (2 - 2ε) log k for large k, and
(1/2 - ε) (2 + δ)^2 ≤ 2 - 2ε finishes the estimate. -/

theorem OMA.solution : OMA.R_Erdos1013_erdos_1013_variants_lower_R1.H4 := by
  intro ε hε
  refine ⟨ε / 2, by positivity, ?_⟩
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  let c := 2 * log (2 + ε / 2) - log (log 2)
  have tlog : Filter.Tendsto (fun k : ℕ => log (k:ℝ)) Filter.atTop Filter.atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tlog.eventually_ge_atTop (c / (2 * ε)),
    Filter.eventually_ge_atTop 1] with k h1 hk1 n hkn
  rw [div_le_iff₀ (by positivity)] at h1
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have hkpos : (0:ℝ) < k := by linarith
  have hL0 := log_nonneg hkR
  have hk2 := sq_nonneg (k:ℝ)
  by_cases hn : n ≤ 1
  · have hlog := log_nonpos (Nat.cast_nonneg n) (by exact_mod_cast hn)
    rw [sqrt_eq_zero_of_nonpos hlog, div_zero] at hkn
    linarith
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hln2 := log_le_log (by norm_num) hn2
  have hlnpos := hl2.trans_le hln2
  rw [le_div_iff₀ (sqrt_pos.2 hlnpos)] at hkn
  have hsq := pow_le_pow_left₀ (by positivity) hkn 2
  rw [mul_pow, mul_pow, sq_sqrt hlnpos.le, sq_sqrt (Nat.cast_nonneg n)] at hsq
  have hApos : (0:ℝ) < (2 + ε / 2) ^ 2 := by positivity
  have hnlow : (k:ℝ) ^ 2 * log 2 / (2 + ε / 2) ^ 2 ≤ n := by
    rw [div_le_iff₀ hApos, mul_comm (n:ℝ)]
    exact (mul_le_mul_of_nonneg_left hln2 hk2).trans hsq
  have e := log_le_log (by positivity) hnlow
  rw [log_div (by positivity) (by positivity),
    log_mul (by positivity) hl2.ne', log_pow, log_pow] at e
  push_cast at e
  have hln : (2 - 2 * ε) * log k ≤ log n := by
    dsimp [c] at h1
    linarith
  have e2 := mul_le_mul_of_nonneg_left hln hk2
  have hpoly : (1 / 2 - ε) * (2 + ε / 2) ^ 2 ≤ 2 - 2 * ε := by
    nlinarith [sq_nonneg ε, pow_pos hε 3]
  have e3 := mul_le_mul_of_nonneg_right hpoly (mul_nonneg hk2 hL0)
  apply le_of_mul_le_mul_left _ hApos
  linarith
