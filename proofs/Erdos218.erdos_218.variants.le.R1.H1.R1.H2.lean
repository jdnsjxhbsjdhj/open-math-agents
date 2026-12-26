import OMAReductions.R_Erdos218_erdos_218_variants_le_R1_H1_R1

/-! Bound the exceptional pairs by summing both gaps and applying Chebyshev's estimate. -/

open Filter Finset Real

private theorem primeBound (N : ℕ) (hn : 20 ≤ (N : ℝ)) (hl : 1 ≤ log N) :
    (Nat.nth Nat.Prime (N+1) : ℝ) ≤ 16 * N * log N := by
  let x : ℝ := 16 * N * log N
  have hp : 0 < (N : ℝ) := by linarith
  have hx : 1 < x := by unfold x; nlinarith
  have hu : log (x+2) ≤ 3 * log N := by
    have h : x+2 ≤ (N : ℝ)^3 := by
      unfold x
      nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) hp.le,
        mul_le_mul_of_nonneg_right hn (sq_nonneg (N : ℝ))]
    simpa using log_le_log (by linarith : 0 < x+2) h |>.trans_eq (log_pow _ _)
  have hv : log x ≤ 3 * log N := (log_le_log (by linarith) (by linarith : x ≤ x+2)).trans hu
  have hc : ((N+1 : ℕ) : ℝ) < Nat.primeCounting ⌊x⌋₊ := by
    apply lt_of_lt_of_le _ (Chebyshev.pi_ge' hx)
    rw [lt_div_iff₀ (log_pos hx)]
    push_cast
    have h₁ := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (N : ℝ)+1)
    have h₂ := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ log 2 by
      linarith [Real.log_two_gt_d9]) (sub_nonneg.mpr hx.le)
    unfold x at h₂
    nlinarith [mul_le_mul_of_nonneg_right hn (by linarith : 0 ≤ log N)]
  have h : N+1 < Nat.count Nat.Prime (⌊x⌋₊+1) := by
    change N+1 < Nat.primeCounting ⌊x⌋₊
    exact_mod_cast hc
  exact (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp
    (Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count h))

private theorem gapSum (N i : ℕ) :
    ∑ n ∈ range N, primeGap (n+i) ≤ Nat.nth Nat.Prime (N+i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, Nat.succ_add]
    have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self (N+i))
    change Nat.nth Nat.Prime (N+i) < Nat.nth Nat.Prime (N+i+1) at h
    rw [Nat.succ_eq_add_one (N+i)]
    unfold primeGap at *
    omega

theorem OMA.solution : OMA.R_Erdos218_erdos_218_variants_le_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos218_erdos_218_variants_le_R1_H1_R1.H2
  have ht : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ (ht.const_div_atTop 32)
  filter_upwards [ht.eventually (eventually_ge_atTop 1), eventually_ge_atTop 20] with N hl hn
  have hn' : 20 ≤ (N : ℝ) := by exact_mod_cast hn
  have hp : 0 < (N : ℝ) := by linarith
  have hl' : 0 < log N := by linarith
  let s := (range N).filter fun n => ⌊(log N)^2⌋₊ < max (primeGap n) (primeGap (n+1))
  have hsum : ∑ n ∈ s, (primeGap n + primeGap (n+1)) ≤ 2 * Nat.nth Nat.Prime (N+1) := by
    apply le_trans (sum_le_sum_of_subset (filter_subset _ _))
    rw [sum_add_distrib, two_mul]
    exact Nat.add_le_add ((gapSum N 0).trans
      ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega))) (gapSum N 1)
  have hb : (s.card : ℝ) * (log N)^2 ≤ 2 * (16 * N * log N) := by
    calc
      _ = ∑ _n ∈ s, (log N)^2 := by simp
      _ ≤ ∑ n ∈ s, ((primeGap n + primeGap (n+1) : ℕ) : ℝ) := by
        apply sum_le_sum
        intro n hn
        exact (Nat.lt_of_floor_lt ((mem_filter.mp hn).2)).le.trans
          (Nat.cast_le.mpr (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)))
      _ ≤ 2 * (Nat.nth Nat.Prime (N+1) : ℝ) := by exact_mod_cast hsum
      _ ≤ _ := by gcongr; exact primeBound N hn' hl
  change (s.card : ℝ) / N ≤ 32 / log N
  rw [div_le_div_iff₀ hp hl']
  apply le_of_mul_le_mul_right _ hl'
  linarith
