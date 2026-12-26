import OMAStatements.S_mo_273643

-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_273643.main := by
  intro M N d A hA rows
  classical
  exact ⟨univ \ rows.biUnion fun i => {j | A i j}, by
    have := card_biUnion_le_card_mul rows _ d fun i _ => hA i
    rw [card_univ_diff, Fintype.card_fin]
    omega, fun i hi j hj => by
    simp at hj
    exact hj i hi⟩
