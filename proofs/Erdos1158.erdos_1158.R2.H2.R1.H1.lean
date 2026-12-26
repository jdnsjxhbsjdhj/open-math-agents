import OMAReductions.R_Erdos1158_erdos_1158_R2_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos1158_erdos_1158_R2_H2_R1.H1 := by
  classical
  intro t r m n _ _ hmn E hu hf
  let v : Fin m ↪ Fin n := Fin.castLEEmb hmn
  let lift : Finset (Fin m) ↪ Finset (Fin n) := ⟨map v, map_injective v⟩
  unfold Hypergraph.partiteExtremalNumber Hypergraph.extremalNumber
  refine (card_map (f := lift) (s := E)).ge.trans (le_sup (f := Finset.card) ?_)
  refine (@Finset.mem_filter _
      (fun H : Finset (Finset (Fin n)) => ¬ H.ContainsCompletePartiteHypergraph t r)
      (fun _ => Classical.propDecidable _) _ _).mpr ⟨mem_powerset.mpr ?_, ?_⟩
  · intro e he
    obtain ⟨s, hs, rfl⟩ := mem_map.mp he
    exact mem_powersetCard.mpr ⟨subset_univ _, ((card_map (f := v) (s := s)).trans (hu s hs))⟩
  · rintro ⟨f, h⟩
    -- A constant transversal witnesses that each vertex lies in the old ground set.
    have old (p : Fin t × Fin r) : ∃ x, v x = f p := by
      obtain ⟨s, _, hs⟩ := mem_map.mp (h (fun _ => p.2))
      have hp : f p ∈ s.map v := by
        change f p ∈ lift s
        rw [hs]
        exact mem_image.mpr ⟨p.1, mem_univ _, rfl⟩
      obtain ⟨x, _, hx⟩ := mem_map.mp hp
      exact ⟨x, hx⟩
    choose g hg using old
    have gi : Function.Injective g := by
      intro x y hxy
      apply f.injective
      rw [← hg, ← hg, hxy]
    apply hf
    refine ⟨⟨g, gi⟩, fun a => ?_⟩
    obtain ⟨s, hs, he⟩ := mem_map.mp (h a)
    change univ.image (fun i => g (i, a i)) ∈ E
    suffices univ.image (fun i => g (i, a i)) = s by rwa [this]
    apply map_injective v
    change s.map v = _ at he
    rw [he, map_eq_image, image_image]
    simp only [Function.comp_def, hg]
