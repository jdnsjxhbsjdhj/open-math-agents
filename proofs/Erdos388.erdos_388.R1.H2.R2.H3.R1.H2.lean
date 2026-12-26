import OMAReductions.R_Erdos388_erdos_388_R1_H2_R2_H3_R1

open Filter

theorem OMA.solution : OMA.R_Erdos388_erdos_388_R1_H2_R2_H3_R1.H2 := by
  intro A
  have hlim : Tendsto (fun k : ℕ => (↑((A+1)*k) : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k (Nat.succ_pos A))
      tendsto_id
  apply eventually_atTop.1
  filter_upwards [hlim.eventually (Chebyshev.eventually_primeCounting_le
      (show (0 : ℝ) < 1 by norm_num)),
    (Real.tendsto_log_atTop.comp hlim).eventually
      (eventually_ge_atTop (4 * (Real.log 4 + 1) * ((A : ℝ) + 1))),
    (Real.tendsto_log_atTop.comp hlim).eventually (eventually_gt_atTop 0)]
    with k hc hl hp
  simp only [Function.comp_apply, Nat.floor_natCast] at hc hl hp
  have he : (Finset.Icc 1 ((A+1)*k)).filter Nat.Prime = Nat.primesLE ((A+1)*k) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩⟩
  rw [he, Nat.primesLE_card_eq_primeCounting]
  have bound : 4 * (Nat.primeCounting ((A+1)*k) : ℝ) ≤ (k : ℝ) := by
    apply (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 4)).trans
    rw [← mul_div_assoc, div_le_iff₀ hp]
    push_cast at hl ⊢
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) k)]
  exact_mod_cast bound
