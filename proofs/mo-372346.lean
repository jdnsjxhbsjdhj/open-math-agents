import OMAStatements.S_mo_372346

open OMA.S_mo_372346

private lemma bernoulli_pow_ge_two (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℝ) ≤ (1 + 1 / (n : ℝ)) ^ n := by
  have hge : (-2 : ℝ) ≤ 1 / (n : ℝ) := by
    have : (0 : ℝ) ≤ 1 / (n : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg n)
    linarith
  have h := one_add_mul_le_pow hge n
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcalc : 1 + (n : ℝ) * (1 / (n : ℝ)) = 2 := by
    field_simp [hn_pos.ne']
    ring
  linarith

private lemma minkowskiWorstSq_step (n : ℕ) (hn : 2 ≤ n) :
    minkowskiWorstSq n ≤ minkowskiWorstSq (n + 1) := by
  have hpos_n : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  have hfac_succ : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hratio : ((n + 1 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) =
      ((n : ℝ) ^ n / (n.factorial : ℝ)) * (1 + 1 / (n : ℝ)) ^ n := by
    rw [hfac_succ, pow_succ]
    have h1 : (1 + 1 / (n : ℝ)) = ((n + 1 : ℝ) / (n : ℝ)) := by
      field_simp [hpos_n.ne']
    rw [h1, div_pow]
    push_cast
    field_simp [hpos_n.ne', hfac_pos.ne']
  have hbase : (2 : ℝ) ≤ (1 + 1 / (n : ℝ)) ^ n := bernoulli_pow_ge_two n (by omega)
  have hsq : (4 : ℝ) ≤ ((1 + 1 / (n : ℝ)) ^ n) ^ 2 := by nlinarith
  have hpi : (1 : ℝ) ≤ ((1 + 1 / (n : ℝ)) ^ n) ^ 2 * (Real.pi / 4) := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have hmw : minkowskiWorstSq (n + 1) =
      minkowskiWorstSq n * (((1 + 1 / (n : ℝ)) ^ n) ^ 2 * (Real.pi / 4)) := by
    simp only [minkowskiWorstSq, Nat.cast_add, Nat.cast_one] at hratio ⊢
    rw [hratio, pow_succ]
    ring
  have hnn : 0 ≤ minkowskiWorstSq n := by
    simp only [minkowskiWorstSq]
    exact mul_nonneg (sq_nonneg _) (pow_nonneg (div_nonneg Real.pi_pos.le (by norm_num)) _)
  rw [hmw]
  nlinarith

private lemma minkowskiWorstSq_gt_two (n : ℕ) (hn : 2 ≤ n) :
    2 < minkowskiWorstSq n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [minkowskiWorstSq, Nat.factorial_two, Nat.cast_ofNat]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  | succ k hk ih =>
    linarith [minkowskiWorstSq_step k hk]

theorem OMA.solution : type_of% @OMA.S_mo_372346.main := by
  refine ⟨?_, minkowskiWorstSq_gt_two, ?_, ?_, ?_⟩
  · intro n r2 hn hr2
    have hpi_pos : (0 : ℝ) < Real.pi / 4 := div_pos Real.pi_pos (by norm_num)
    have hpi_le : Real.pi / 4 ≤ 1 := by linarith [Real.pi_lt_four]
    have hpow : (Real.pi / 4) ^ n ≤ (Real.pi / 4) ^ (2 * r2) :=
      pow_le_pow_of_le_one hpi_pos.le hpi_le hr2
    have hfac_nn : 0 ≤ (((n : ℝ) ^ n / (n.factorial : ℝ)) ^ 2) := sq_nonneg _
    have hcmp : minkowskiWorstSq n ≤ minkowskiSq n r2 := by
      simp only [minkowskiWorstSq, minkowskiSq]
      exact mul_le_mul_of_nonneg_left hpow hfac_nn
    linarith [minkowskiWorstSq_gt_two n hn]
  · intro i hi
    interval_cases i <;> rfl
  · simp [Finset.sum_range_succ, bettiS3]
  · refine ⟨rfl, rfl, rfl⟩
