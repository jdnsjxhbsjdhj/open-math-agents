import OMAStatements.S_mo_442757

open OMA.S_mo_442757


theorem OMA.solution : type_of% @OMA.S_mo_442757.main := by
  classical
  intro X F U V s t
  constructor
  · intro h
    let g : ∀ x, x ∈ U ∪ V → F x := fun x hx =>
      if hu : x ∈ U then s x hu else t x (Or.resolve_left hx hu)
    have l : ∀ x hu, g x (Or.inl hu) = s x hu := by
      intro x hu
      simp [g, hu]
    have r : ∀ x hv, g x (Or.inr hv) = t x hv := by
      intro x hv
      by_cases hu : x ∈ U
      · exact (l x hu).trans (h x hu hv)
      · simp [g, hu]
    refine ⟨g, ⟨l, r⟩, ?_⟩
    rintro f ⟨a, b⟩
    funext x hx
    rcases hx with hu | hv
    · exact (a x hu).trans (l x hu).symm
    · exact (b x hv).trans (r x hv).symm
  · rintro ⟨g, ⟨a, b⟩, _⟩ x hu hv
    exact (a x hu).symm.trans (b x hv)
