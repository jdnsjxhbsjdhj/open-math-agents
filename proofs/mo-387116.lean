import OMAStatements.S_mo_387116

theorem OMA.solution : type_of% @OMA.S_mo_387116.main := by
  intro R _ _ n f g
  constructor
  · rintro ⟨H, h0, h1⟩
    funext i
    apply Units.ext
    obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.mp (H i).isUnit
    specialize h0 i
    specialize h1 i
    rw [← hr, Polynomial.eval_C] at h0 h1
    exact h0.symm.trans h1
  · rintro rfl
    refine ⟨fun i => Units.map Polynomial.C.toMonoidHom (f i), ?_, ?_⟩
    · intro i
      exact Polynomial.eval_C
    · intro i
      exact Polynomial.eval_C
