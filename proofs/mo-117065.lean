import OMAStatements.S_mo_117065

theorem OMA.solution : type_of% @OMA.S_mo_117065.main := by
  refine ⟨fun g => by ring, ?_, ?_, fun g => by ring⟩
  · intro r G _ f hf
    classical
    refine ⟨Finset.univ.image (fun i => f (FreeGroup.of i)), ?_, ?_⟩
    · exact Finset.card_image_le.trans (by simp)
    · have h : ((Finset.univ.image (fun i => f (FreeGroup.of i)) : Finset G) : Set G)
          = f '' Set.range (FreeGroup.of : Fin r → FreeGroup (Fin r)) := by
        ext x
        simp
      rw [h, ← MonoidHom.map_closure, FreeGroup.closure_range_of]
      exact Subgroup.map_top_of_surjective f hf
  · intro V E F g r _ _ h1 h2
    exact ⟨⟨fun h => by omega, fun h => by omega⟩, by omega⟩
