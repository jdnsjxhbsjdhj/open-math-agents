import OMAReductions.R_Erdos544_erdos_544_parts_ii_R1_H2_R2

-- Adapted from @bennybuoy's proof in #285190, embedding directly into the complement.
theorem OMA.solution : OMA.R_Erdos544_erdos_544_parts_ii_R1_H2_R2.H1 := by
  classical
  intro n d k ramsey G ht D hd
  obtain ⟨e⟩ : Nonempty (Fin n ↪ ↥(Dᶜ : Finset (Fin (n + d)))) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_fin, Fintype.card_coe, Finset.card_compl]
    omega
  let f := e.trans (Function.Embedding.subtype _)
  obtain ⟨A, ha, hi⟩ := ramsey (G.comap f) (fun u v w => ht (f u) (f v) (f w))
  refine ⟨A.map f, by simpa using ha, Finset.disjoint_left.mpr ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_compl.mp (e i).property
  · simpa only [Finset.forall_mem_map, SimpleGraph.comap_adj] using hi
