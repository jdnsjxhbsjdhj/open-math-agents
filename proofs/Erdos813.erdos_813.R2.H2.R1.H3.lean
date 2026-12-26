import OMAReductions.R_Erdos813_erdos_813_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos813_erdos_813_R2_H2_R1.H3 := by
  intro m n hmn G hG
  let e : Fin m ↪ Fin n := Fin.castLEEmb hmn
  refine ⟨G.comap e, ?_, ?_⟩
  · intro S hS
    obtain ⟨t, ht, hc⟩ := hG (S.map e) (by simpa using hS)
    obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.mp ht
    refine ⟨u, hu, ?_, by simpa using hc.card_eq⟩
    intro x hx y hy hxy
    exact hc.isClique (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
      (Finset.mem_map.mpr ⟨y, hy, rfl⟩) (e.injective.ne hxy)
  · obtain ⟨s, hs⟩ := (G.comap e).exists_isNClique_cliqueNum
    have hc : G.IsClique (↑(s.map e)) := by
      intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      exact hs.isClique ha hb (fun hab => hxy (congrArg e hab))
    simpa only [Finset.card_map, hs.card_eq] using hc.card_le_cliqueNum
