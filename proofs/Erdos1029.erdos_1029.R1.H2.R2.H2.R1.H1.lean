import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H2_R2_H2_R1.H1 := by
  classical
  intro N k b P hk hcard hbound
  let matchings : Set (Finset (Finset (Fin N))) :=
    {F | (∀ S ∈ F, P S) ∧ (F : Set (Finset (Fin N))).PairwiseDisjoint id}
  have hne : matchings.Nonempty := ⟨∅, by simp [matchings]⟩
  obtain ⟨F, ⟨hP, hdis⟩, hmax⟩ :=
    matchings.exists_max_image Finset.card (Set.toFinite _) hne
  refine ⟨F.biUnion id, ?_, ?_⟩
  · exact (Finset.card_biUnion_le_card_mul F id k
      (fun S hS => (hcard S (hP S hS)).le)).trans (hbound F hP hdis)
  intro S hS havoid
  have sep : ∀ T ∈ F, Disjoint S T := by
    intro T hT
    exact Finset.disjoint_left.mpr fun x hx hxT =>
      Finset.disjoint_left.mp havoid hx (Finset.mem_biUnion.mpr ⟨T, hT, hxT⟩)
  have hfresh : S ∉ F := by
    intro h
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < S.card by rw [hcard S hS]; exact hk)
    exact Finset.disjoint_left.mp (sep S h) hx hx
  have hnew : insert S F ∈ matchings := by
    constructor
    · intro T hT
      rcases Finset.mem_insert.mp hT with rfl | h
      · exact hS
      · exact hP T h
    · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
      exact ⟨hdis, fun T hT _ => sep T hT⟩
  have hle := hmax _ hnew
  rw [Finset.card_insert_of_notMem hfresh] at hle
  exact Nat.not_succ_le_self _ hle
