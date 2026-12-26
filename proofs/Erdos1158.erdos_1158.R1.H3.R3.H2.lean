import OMAReductions.R_Erdos1158_erdos_1158_R1_H3_R3

open scoped Classical

theorem OMA.solution : OMA.R_Erdos1158_erdos_1158_R1_H3_R3.H2 := by
  intro n t r hr G _hu
  let copies := Finset.univ.filter fun f : Fin t × Fin r ↪ Fin n =>
    ∀ a : Fin t → Fin r, (Finset.univ.image fun j => f (j, a j)) ∈ G
  let zero : Fin t → Fin r := fun _ => ⟨0, hr⟩
  let edge := fun f : Fin t × Fin r ↪ Fin n =>
    Finset.univ.image fun j => f (j, zero j)
  let deleted := copies.image edge
  have sub : deleted ⊆ G := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp hf).2 zero
  refine ⟨G \ deleted, Finset.sdiff_subset, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have hcopy : f ∈ copies := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun a => (Finset.mem_sdiff.mp (hf a)).1⟩
    exact (Finset.mem_sdiff.mp (hf zero)).2 (Finset.mem_image_of_mem edge hcopy)
  · exact (Finset.card_sdiff_add_card_eq_card sub).symm.le.trans
      (Nat.add_le_add_left (Finset.card_image_le) _)
