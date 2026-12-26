import OMAReductions.R_Erdos1052_erdos_1052_R15_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R15_H2_R1_H2_R1.H1 := by
  intro S f q hq hf
  have hn : ∀ p ∈ S, f p ≠ 0 := fun p hp => (hf p hp).ne'
  rw [Finset.card_filter, Nat.factorization_prod_apply hn]
  refine Finset.sum_le_sum fun p hp => ?_
  split
  · next hd => exact hq.factorization_pos_of_dvd (hn p hp) hd
  · exact Nat.zero_le _
