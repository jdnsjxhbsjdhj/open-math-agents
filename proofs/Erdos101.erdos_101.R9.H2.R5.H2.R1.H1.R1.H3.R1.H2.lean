import OMAReductions.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R1_H3_R1

/-! Removing edges that contain a forbidden pair. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R1_H3_R1.H2 := by
  classical
  intro α β W A D h
  let B := W.filter fun w => ∃ p ∈ D, p.1 ∈ A w ∧ p.2 ∈ A w
  have aux (w : B) : ∃ p : D, p.val.1 ∈ A w ∧ p.val.2 ∈ A w := by
    obtain ⟨p,hp,ha⟩ := (Finset.mem_filter.mp w.property).2
    exact ⟨⟨p,hp⟩,ha⟩
  choose f hf using aux
  have hc : B.card ≤ D.card := by
    apply Finset.card_le_card_of_injective (f := f)
    intro a b he
    apply Subtype.ext
    by_contra hab
    have hb := hf b
    rw [← he] at hb
    exact h _ (f a).property a (Finset.mem_filter.mp a.property).1 b
      (Finset.mem_filter.mp b.property).1 hab ⟨(hf a).1,(hf a).2,hb⟩
  refine ⟨W \ B, Finset.sdiff_subset, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (show B ⊆ W from Finset.filter_subset ..)]
    omega
  · intro w hw p hp ha
    obtain ⟨hw,hb⟩ := Finset.mem_sdiff.mp hw
    exact hb (Finset.mem_filter.mpr ⟨hw,p,hp,ha⟩)
