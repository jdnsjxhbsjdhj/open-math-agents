import OMAReductions.R_Erdos357_erdos_357_variants_infinite_set_sum_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos357_erdos_357_variants_infinite_set_sum_R1_H2_R1.H1 := by
  intro x y hx hstep hy
  obtain ⟨C, hC⟩ := hy
  refine summable_of_sum_range_le (c := 2 * (x 0 + C)) hx fun N => ?_
  have h : (∑ k ∈ Finset.range N, x k) + 2 * x N ≤
      2 * (x 0 + ∑ k ∈ Finset.range N, y k) := by
    induction N with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith [hstep n]
  linarith [hx N, hC N]
