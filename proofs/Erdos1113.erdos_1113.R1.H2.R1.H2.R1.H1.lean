import OMAReductions.R_Erdos1113_erdos_1113_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1113_erdos_1113_R1_H2_R1_H2_R1.H1 := by
  classical
  intro S d E hd spaced cover
  let N := ∏ p ∈ S, d p
  have hN : 0 < N := Finset.prod_pos hd
  let A := fun p => (Finset.range N).filter (E p)
  have total : N ≤ ∑ p ∈ S, (A p).card := by
    have sub : Finset.range N ⊆ S.biUnion A := by
      intro i hi
      obtain ⟨p, hp, he⟩ := cover i
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hi, he⟩⟩
    simpa using (Finset.card_le_card sub).trans Finset.card_biUnion_le
  apply le_of_mul_le_mul_left _ (show (0 : ℚ) < N by exact_mod_cast hN)
  rw [mul_one, Finset.mul_sum]
  refine le_trans (b := ∑ p ∈ S, ((A p).card : ℚ)) (by exact_mod_cast total) ?_
  refine Finset.sum_le_sum fun p hp => ?_
  have pos := hd p hp
  obtain ⟨k, hk⟩ : d p ∣ N := Finset.dvd_prod_of_mem d hp
  -- Each block of length d p contains at most one covered index for p.
  have unique : ∀ i ∈ A p, ∀ j ∈ A p, i / d p = j / d p → i ≤ j → i = j := by
    intro i hi j hj eq hij
    by_contra ne
    have lower := Nat.le_of_dvd (show 0 < j - i by omega)
      (spaced p hp i j hij (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
    have h := Nat.mod_add_div i (d p)
    rw [eq] at h
    have := Nat.mod_add_div j (d p)
    have := Nat.mod_lt j pos
    omega
  have bound : (A p).card ≤ (Finset.range k).card := by
    apply Finset.card_le_card_of_injOn (fun i => i / d p)
    · intro i hi
      apply Finset.mem_range.mpr
      rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm, ← hk]
      exact Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    · intro i hi j hj eq
      rcases le_total i j with h | h
      · exact unique i hi j hj eq h
      · exact (unique j hj i hi eq.symm h).symm
  rw [Finset.card_range] at bound
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by exact_mod_cast pos : (0 : ℚ) < d p)]
  exact_mod_cast (Nat.mul_le_mul_right (d p) bound).trans_eq ((Nat.mul_comm _ _).trans hk.symm)
