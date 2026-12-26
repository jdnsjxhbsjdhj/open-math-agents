import OMAReductions.R_Erdos1052_erdos_1052_R25_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R25_H2_R1.H1 := by
  intro K
  have hfin := (Set.finite_Iic K).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R25.finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hfin.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn hk
  apply hA
  exact ⟨n, Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr hk) ⟨hn, rfl⟩, rfl⟩
