import OMAStatements.S_arxiv_1803_01377
-- Extend the interpolated values from the image of B along the injection B -> Nat, and compare homs on generators.

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_01377.main := fun S A _ ⟨w, hw⟩ B ⟨i, hi⟩ =>
  ⟨(FreeSemigroup.lift (w ∘ i) ∘ ·), fun u => ⟨fun h v =>
    have ⟨p, hp⟩ := h v
    have ⟨q, hq⟩ := hw (i.extend (p ∘ .of) v)
    ⟨q, fun n => hp n ▸ DFunLike.congr_fun (FreeSemigroup.hom_ext (f := q.comp _) (by
      ext; simp [hq, hi.extend_apply])) _⟩, fun h v => have ⟨q, h⟩ := h v; ⟨q.comp _, h⟩⟩⟩
