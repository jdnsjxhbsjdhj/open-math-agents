import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro A E _ _ x B hB
  have sub : B ⊆ (Finset.univ : Finset ((Fin 4 × E) × A)).image
      (fun p => Function.update (x p.1.2) p.1.1 p.2) := by
    intro q hq
    obtain ⟨e, i, h⟩ := hB q hq
    refine Finset.mem_image.mpr ⟨((i, e), q i), Finset.mem_univ _, ?_⟩
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj, h j hj]
  simpa using (Finset.card_le_card sub).trans Finset.card_image_le
