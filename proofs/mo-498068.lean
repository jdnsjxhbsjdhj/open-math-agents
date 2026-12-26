import OMAStatements.S_mo_498068

open OMA.S_mo_498068

theorem OMA.solution : type_of% @OMA.S_mo_498068.main := by
  intro G X A inst L
  refine ⟨⟨?_, ?_⟩, fun g x => L.tgt (L.lift x g), ?_, ?_, ?_⟩
  all_goals try dsimp only
  · intro a b e
    simpa only [L.unique] using congrArg (fun p : X × G => L.lift p.1 p.2) e
  · rintro ⟨x,g⟩
    exact ⟨L.lift x g, Prod.ext (L.start x g) (L.mark x g)⟩
  · intro a
    rw [L.unique]
  · intro x
    obtain ⟨a, ha, hb, hc⟩ := L.unit x
    rw [← ha, ← hb, L.unique, hc, ha]
  · intro g h x
    obtain ⟨c, hc, hd, he⟩ := L.comp (L.lift x h)
      (L.lift (L.tgt (L.lift x h)) g) (L.start _ _).symm
    rw [L.start] at hc
    rw [L.mark, L.mark] at hd
    have e := L.unique c
    rw [hc, hd] at e
    rw [e, he]
