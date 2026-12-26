import OMAReductions.R_Erdos20_erdos_20_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos20_erdos_20_R2_H2_R1_H2_R1.H1 := by
  intro n m k G C hu
  let L := (G.filter (fun A => C ⊆ A)).image (fun A => A \ C)
  have restore (B : Finset (Fin n)) (hb : B ∈ L) :
      C ∪ B ∈ G ∧ (C ∪ B) \ C = B := by
    obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hg, hc⟩ := Finset.mem_filter.mp ha
    rw [Finset.union_sdiff_of_subset hc]
    exact ⟨hg, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro B hb
    obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hg, hc⟩ := Finset.mem_filter.mp ha
    exact ⟨by rw [Finset.card_sdiff_of_subset hc, hu A hg],
      Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2⟩
  · intro T hd
    apply Finset.card_bij' (fun B _ => C ∪ B) (fun A _ => A \ C)
    · intro B hb
      obtain ⟨hl, ht⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨(restore B hl).1, Finset.union_subset_union_right ht⟩
    · intro A ha
      obtain ⟨hg, hct⟩ := Finset.mem_filter.mp ha
      obtain ⟨hc, ht⟩ := Finset.union_subset_iff.mp hct
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨A, Finset.mem_filter.mpr ⟨hg, hc⟩, rfl⟩,
        fun x hx => Finset.mem_sdiff.mpr ⟨ht hx, Finset.disjoint_left.mp hd hx⟩⟩
    · exact fun B hb => (restore B (Finset.mem_filter.mp hb).1).2
    · exact fun A ha => Finset.union_sdiff_of_subset
        (Finset.union_subset_iff.mp (Finset.mem_filter.mp ha).2).1
  · rintro ⟨S, hs, hk, K, hK⟩
    refine ⟨S.image (fun B => C ∪ B), ?_, ?_, C ∪ K, ?_⟩
    · intro A ha
      obtain ⟨B, hb, rfl⟩ := Finset.mem_image.mp ha
      exact (restore B (hs hb)).1
    · rw [Finset.card_image_of_injOn, hk]
      intro A ha B hb he
      calc
        A = (C ∪ A) \ C := (restore A (hs ha)).2.symm
        _ = (C ∪ B) \ C := by rw [show C ∪ A = C ∪ B from he]
        _ = B := (restore B (hs hb)).2
    · intro X hx Y hy hne
      obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨B, hb, rfl⟩ := Finset.mem_image.mp hy
      have hab : A ≠ B := fun e => hne (by rw [e])
      rw [← hK A ha B hb hab]
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      tauto
