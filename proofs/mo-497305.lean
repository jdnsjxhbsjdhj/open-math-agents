import OMAStatements.S_mo_497305

open OMA.S_mo_497305

theorem OMA.solution : type_of% @OMA.S_mo_497305.main := by
  intro bad total w B T hb ht hw small sb st div
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N, hn⟩ := small (ε / 2) (by linarith)
  let c := fun d => if d ∈ Finset.range N then bad d else (0 : ℝ)
  let M := ∑ d ∈ Finset.range N, bad d
  have sc : HasSum c M := by
    have eq : M = ∑ d ∈ Finset.range N, c d := by
      apply Finset.sum_congr rfl
      intro d hd
      exact (if_pos hd).symm
    rw [eq]
    exact hasSum_sum_of_ne_finset_zero (fun d hd => if_neg hd)
  filter_upwards [div.eventually (Filter.eventually_gt_atTop (max 0 (M / (ε / 2))))] with k hk
  have pos := lt_of_le_of_lt (le_max_left _ _) hk
  have hm := (div_lt_iff₀ (show 0 < ε / 2 by linarith)).mp
    (lt_of_le_of_lt (le_max_right _ _) hk)
  have upper : B k ≤ M + ε / 2 * T k := by
    refine hasSum_le (fun d => ?_) (sb k) (sc.add ((st k).mul_left (ε / 2)))
    change bad d * w k d ≤ c d + ε / 2 * (total d * w k d)
    unfold c
    split_ifs with h
    · exact (mul_le_of_le_one_right (hb d) (hw k d).2).trans
        (le_add_of_nonneg_right (mul_nonneg (by linarith) (mul_nonneg (ht d) (hw k d).1)))
    · rw [zero_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hn d (by simpa using h)) (hw k d).1
  have low : 0 ≤ B k := hasSum_le (fun d => mul_nonneg (hb d) (hw k d).1) hasSum_zero (sb k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg low pos.le), div_lt_iff₀ pos]
  linarith
