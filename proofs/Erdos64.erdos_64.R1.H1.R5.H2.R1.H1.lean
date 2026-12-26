import OMAReductions.R_Erdos64_erdos_64_R1_H1_R5_H2_R1

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R5_H2_R1.H1 := by
  classical
  intro V G _ _ S A b avoid
  let L : SimpleGraph S := {
    Adj := fun x y => G.Adj x.val y.val ∧ (b = false ∨ ¬ (x.val ∈ A ↔ y.val ∈ A))
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp_right fun hn e => hn e.symm⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩
  }
  letI : DecidableRel L.Adj := Classical.decRel _
  refine ⟨L, inferInstance, ?_, ?_, ?_⟩
  · intro x
    rw [← card_neighborFinset_eq_degree]
    apply Finset.card_bij (fun y _ => y.val)
    · intro y hy
      have h := (L.mem_neighborFinset x y).mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr h.1, y.property⟩, h.2⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro y hy
      obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hy
      obtain ⟨hg, hs⟩ := Finset.mem_inter.mp hm
      exact ⟨⟨y, hs⟩, (L.mem_neighborFinset _ _).mpr
        ⟨(G.mem_neighborFinset _ _).mp hg, hc⟩, rfl⟩
  · intro hb x y h
    exact h.2.resolve_left (by simp [hb])
  · rintro ⟨k, v, w, hk, hw, hl⟩
    let f : L →g G := ⟨Subtype.val, fun h => h.1⟩
    exact avoid ⟨k, f v, w.map f, hk, hw.map (f := f) Subtype.val_injective,
      (w.length_map f).trans hl⟩
