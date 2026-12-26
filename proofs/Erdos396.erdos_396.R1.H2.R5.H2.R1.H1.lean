import OMAReductions.R_Erdos396_erdos_396_R1_H2_R5_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R5_H2_R1.H1 := by
  intro p n a hp ha hcarry
  letI : Fact p.Prime := ⟨hp⟩
  -- Choose a counting interval that includes the given carry.
  let b := max a (Nat.log p (n + n)) + 1
  have hb : Nat.log p (n + n) < b := Nat.lt_succ_of_le (le_max_right _ _)
  have hv : 0 < padicValNat p ((n + n).choose n) := by
    rw [padicValNat_choose' hb]
    exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨ha, Nat.lt_succ_of_le (le_max_left _ _)⟩,
        by simpa only [two_mul] using hcarry⟩⟩
  have hd := Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) hv
  rw [sub_one_mul_padicValNat_choose_eq_sub_sum_digits'] at hd
  rw [two_mul, two_mul]
  exact Nat.lt_of_sub_pos hd
