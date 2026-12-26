import OMAReductions.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R2

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R2.H2 := by
  classical
  intro n hn G hG
  have htop : 2 * n + 1 ≤ (⊤ : SimpleGraph (Fin n)).edgeSet.ncard := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin, Nat.choose_two_right]
    have h := Nat.mul_le_mul_left n (show 5 ≤ n - 1 by omega)
    omega
  obtain ⟨E, hGE, hE, hcard⟩ :=
    Set.exists_subsuperset_card_eq (edgeSet_mono le_top) hG htop
  refine ⟨fromEdgeSet E, by simpa only [le_fromEdgeSet_iff] using hGE, ?_⟩
  have hd : Disjoint E Sym2.diagSet :=
    Set.disjoint_left.mpr (hE.trans (⊤ : SimpleGraph (Fin n)).edgeSet_subset_compl_diagSet)
  rw [edgeSet_fromEdgeSet, hd.sdiff_eq_left, hcard]
