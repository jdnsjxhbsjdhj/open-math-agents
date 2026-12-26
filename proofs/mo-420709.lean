import OMAStatements.S_mo_420709

/-!
Source: https://mathoverflow.net/questions/420709
Credit: @Kay0k1

Degree −1 algebra of the localized logarithm. Given localization q, the comparison equivalence e and logarithm L, compute the kernel as a pullback and the full image when q is surjective. No spectrum construction or calculation of q is assumed available from Lean.
-/

-- Shorter proof by KoaOkano.
theorem OMA.solution : type_of% @OMA.S_mo_420709.main := by
  intro P U V R _ _ _ _ q e L
  let f := L.comp (e.symm.toAddMonoidHom.comp q)
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x u h
    simp [f,h]
  · intro x
    constructor
    · exact fun h => ⟨e.symm (q x), h, e.apply_symm_apply _⟩
    · rintro ⟨u,hu,h⟩
      simp [f,← h,hu]
  · intro h
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨e.symm (q x),rfl⟩
    · rintro ⟨u,rfl⟩
      obtain ⟨x,hx⟩ := h (e u)
      exact ⟨x,by simp [f,hx]⟩
  · intro g h
    exact AddMonoidHom.ext fun x => h.1 x (e.symm (q x)) (e.apply_symm_apply _).symm
