import OMAReductions.R_Erdos417_erdos_417_parts_ii_R1_H3_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos417_erdos_417_parts_ii_R1_H3_R1_H2_R1.H1 := by
  intro s t A ht hA
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image t (fun n => (s.filter (fun k => n ∈ A k)).card) ht
  refine ⟨n, hn, ?_⟩
  have e1 : ∀ k ∈ s, (A k).card = (t.filter (fun m => m ∈ A k)).card := by
    intro k hk; congr 1; ext m; simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨hA k hk h, h⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl e1]
  have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := s) (t := t) (r := fun k m => m ∈ A k)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
  rw [this]
  calc _ ≤ ∑ m ∈ t, (s.filter (fun k => n ∈ A k)).card := Finset.sum_le_sum fun m hm => hmax m hm
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]
