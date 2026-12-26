import OMAReductions.R_Erdos323_erdos_323_parts_ii_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos323_erdos_323_parts_ii_R1_H2_R1_H2_R1.H1 := by
  intro N r a
  let S := Finset.univ.image (fun v : Fin r → Fin N => ∑ i, a (v i))
  let T := S ×ˢ (Finset.univ : Finset (Fin N))
  refine le_trans (b := (T.image (fun p => a p.2 + p.1)).card) ?_ ?_
  · apply Finset.card_le_card
    intro n hn
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hn
    refine Finset.mem_image.mpr ⟨(∑ i : Fin r, a (v i.succ), v 0), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr
        ⟨fun i => v i.succ, Finset.mem_univ _, rfl⟩, Finset.mem_univ _⟩
    · exact (Fin.sum_univ_succ (fun i => a (v i))).symm
  · exact Finset.card_image_le.trans (by simp [T, S])
