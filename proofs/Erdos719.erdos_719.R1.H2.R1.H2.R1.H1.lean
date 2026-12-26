import OMAReductions.R_Erdos719_erdos_719_R1_H2_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos719_erdos_719_R1_H2_R1_H2_R1.H1 := by
  classical
  intro m r hr F hu hi
  by_cases hn : F.Nonempty
  · obtain ⟨A,hA⟩ := hn
    have common (X) (hx : X ∈ F) (S) (hs : S ∈ F) :
        ∃ e : Finset (Fin m), e ⊆ X ∧ e ⊆ S ∧ e.card = r := by
      obtain ⟨e,he,hf⟩ := not_disjoint_iff.mp (hi X hx S hs)
      exact ⟨e,(mem_powersetCard.mp he).1,(mem_powersetCard.mp hf).1,
        (mem_powersetCard.mp he).2⟩
    by_cases hb : ∃ B ∈ F, B ≠ A
    · obtain ⟨B,hB,ne⟩ := hb
      obtain ⟨e,ea,eb,ce⟩ := common A hA B hB
      have ca := hu A hA
      have cb := hu B hB
      let U := A ∪ B
      have cu : U.card = r + 2 := by
        have lower := card_le_card (show e ⊆ A ∩ B from subset_inter ea eb)
        have strict : A ⊂ U := by
          refine ⟨subset_union_left, fun back => ne ?_⟩
          exact eq_of_subset_of_card_le (subset_union_right.trans back) (by omega)
        have upper := card_union_add_card_inter A B
        have size := card_lt_card strict
        unfold U at *
        omega
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < e.card by omega)
      let face := fun x => (U.erase y).erase x
      have count : (e.erase y).card = r - 1 := by rw [card_erase_of_mem hy,ce]
      refine ⟨insert e ((e.erase y).image face),?_,?_⟩
      · intro S hs
        by_cases sub : e ⊆ S
        · exact ⟨e,mem_insert_self _ _,mem_powersetCard.mpr ⟨sub,ce⟩⟩
        obtain ⟨z,hz,out⟩ := not_subset.mp sub
        have rest (X) (hx : X ∈ F) (hzx : z ∈ X) : X.erase z ⊆ S := by
          obtain ⟨d,dx,ds,cd⟩ := common X hx S hs
          have eq : d = X.erase z := by
            apply eq_of_subset_of_card_le
            · intro i hi
              exact mem_erase.mpr ⟨fun h => out (h ▸ ds hi),dx hi⟩
            · rw [card_erase_of_mem hzx,hu X hx,cd]
              omega
          exact eq ▸ ds
        obtain ⟨x,hx,hxz⟩ : ∃ x ∈ e.erase y, z = x ∨ z = y := by
          by_cases h : z = y
          · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (e.erase y).card by omega)
            exact ⟨x,hx,Or.inr h⟩
          exact ⟨z,mem_erase.mpr ⟨h,hz⟩,Or.inl rfl⟩
        refine ⟨face x,mem_insert_of_mem (mem_image_of_mem face hx),
          mem_powersetCard.mpr ⟨?_,?_⟩⟩
        · intro i hi
          obtain ⟨ix,iy,iu⟩ := show i ≠ x ∧ i ≠ y ∧ i ∈ U by
            simpa [face] using hi
          have iz : i ≠ z := by rcases hxz with h|h <;> grind
          rcases mem_union.mp iu with ha|hb
          · exact rest A hA (ea hz) (mem_erase.mpr ⟨iz,ha⟩)
          · exact rest B hB (eb hz) (mem_erase.mpr ⟨iz,hb⟩)
        · have yu : y ∈ U := mem_union_left _ (ea hy)
          have xu : x ∈ U.erase y := mem_erase.mpr
            ⟨(mem_erase.mp hx).1,mem_union_left _ (ea (mem_erase.mp hx).2)⟩
          unfold face
          rw [card_erase_of_mem xu,card_erase_of_mem yu,cu]
          omega
      · have := card_insert_le e ((e.erase y).image face)
        have bound : ((e.erase y).image face).card ≤ (e.erase y).card := card_image_le
        omega
    · obtain ⟨e,ea,_,ce⟩ := common A hA A hA
      refine ⟨{e},?_,by rw [card_singleton]; omega⟩
      intro S hs
      have eq : S = A := by by_contra h; exact hb ⟨S,hs,h⟩
      subst S
      exact ⟨e,mem_singleton_self _,mem_powersetCard.mpr ⟨ea,ce⟩⟩
  · exact ⟨∅,fun S hs => (hn ⟨S,hs⟩).elim,by simp⟩
