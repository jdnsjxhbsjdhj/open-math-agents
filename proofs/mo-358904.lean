import OMAStatements.S_mo_358904

open OMA.S_mo_358904

theorem OMA.solution : type_of% @OMA.S_mo_358904.main := by
  intro P L E K good emb F hi hc
  constructor
  · intro h
    choose l hl using hc
    choose C hC using fun p => h (l p) (l p) p (hl p) (hl p)
    refine ⟨C, ?_, ?_⟩
    · intro m p hm
      obtain ⟨c, h1, h2⟩ := h (l p) m p (hl p) hm
      rw [hi (l p) ((hC p).1.trans h1.symm), h2]
    · intro D hD
      funext p
      exact hi (l p) ((hD _ _ (hl p)).trans (hC p).1.symm)
  · rintro ⟨C, hC, _⟩ l m p hl hm
    exact ⟨C p, hC l p hl, hC m p hm⟩
