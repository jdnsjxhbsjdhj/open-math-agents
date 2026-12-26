import OMAReductions.R_Erdos1052_erdos_1052_R18_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R18_H2_R1.H1 := by
  intro k
  induction k with
  | zero =>
    refine ⟨1, by norm_num, ?_⟩
    intro S hc _ _
    have : S = ∅ := card_eq_zero.mp (by omega)
    simp [this]
  | succ k ih =>
    obtain ⟨b, hb, bound⟩ := ih
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / (2 - b))
    let P (S : Finset ℕ) := ∏ q ∈ S, (1 + (q : ℝ)⁻¹)
    let F := (range N).powerset.filter (fun S => P S < 2)
    have hf : F.Nonempty := by
      refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
      norm_num [P]
    obtain ⟨A, ha, hmax⟩ := exists_max_image F P hf
    have hn : (0 : ℝ) < N := lt_trans (by exact div_pos (by norm_num) (by linarith)) hN
    have hgap : b + 2 / N < 2 := by
      have h := (div_lt_iff₀ (by linarith : 0 < 2 - b)).mp hN
      exact (lt_sub_iff_add_lt'.mp ((div_lt_iff₀ hn).mpr (by linarith : (2 : ℝ) < (2 - b) * N)))
    refine ⟨max (P A) (b + 2 / N), max_lt (mem_filter.mp ha).2 hgap, ?_⟩
    intro S hc hp hs
    by_cases hsub : S ⊆ range N
    · exact le_max_of_le_left (hmax S (mem_filter.mpr ⟨mem_powerset.mpr hsub, hs⟩))
    obtain ⟨q, hq, hout⟩ := not_subset.mp hsub
    have hqn : (N : ℝ) ≤ q := by exact_mod_cast le_of_not_gt (fun h => hout (mem_range.mpr h))
    have hi : (q : ℝ)⁻¹ ≤ (N : ℝ)⁻¹ := inv_anti₀ hn hqn
    rw [← mul_prod_erase S _ hq] at hs ⊢
    have ht : 0 ≤ P (S.erase q) := prod_nonneg fun i _ => by positivity
    change (1 + (q : ℝ)⁻¹) * P (S.erase q) < 2 at hs
    have ht2 : P (S.erase q) < 2 := by
      nlinarith [mul_nonneg (show 0 ≤ (q : ℝ)⁻¹ by positivity) ht]
    have hb' : P (S.erase q) ≤ b := bound _ (by rw [card_erase_of_mem hq]; omega)
      (fun i hi' => hp i (mem_of_mem_erase hi')) ht2
    apply le_max_of_le_right
    change (1 + (q : ℝ)⁻¹) * P (S.erase q) ≤ b + 2 / N
    rw [div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left ht2.le (show 0 ≤ (q : ℝ)⁻¹ by positivity)]
