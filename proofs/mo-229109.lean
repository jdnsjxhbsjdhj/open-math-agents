import OMAStatements.S_mo_229109


theorem OMA.solution : type_of% @OMA.S_mo_229109.main := by
  intro a b
  refine ⟨?_, ?_, ?_⟩
  · intro v
    ext <;> dsimp <;> ring
  · intro v
    ext <;> dsimp <;> ring
  · constructor
    · intro h
      have ha := congrArg Prod.fst (h (0, 1))
      have hb := congrArg Prod.snd (h (1, 0))
      dsimp at ha hb
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩ v
      simp
