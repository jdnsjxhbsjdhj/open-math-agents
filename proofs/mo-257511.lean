import OMAStatements.S_mo_257511

open OMA.S_mo_257511

theorem OMA.solution : type_of% @OMA.S_mo_257511.main := by
  intro R _ p u
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c d
    constructor
    · intro h
      simpa using h 1 0
    · rintro ⟨rfl, rfl⟩ x y
      apply Prod.ext <;> dsimp <;> ring
  · intros
    ring
  · intros
    apply Prod.ext <;> dsimp <;> ring
  · intro E he h
    apply he
    simpa using (congrArg Prod.fst (h 1 0)).symm
