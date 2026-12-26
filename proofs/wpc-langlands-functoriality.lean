import OMAStatements.S_wpc_langlands_functoriality

-- Credit: @pankajarm

open OMA.S_wpc_langlands_functoriality

theorem OMA.disproof : ¬ (type_of% @OMA.S_wpc_langlands_functoriality.main) := by
  intro h
  let D : FunctorialityData ℚ := {
    Place := Unit
    AutomorphicH := Unit
    AutomorphicG := Empty
    DualH := Unit
    DualG := Unit
    lHom := id
    unramifiedH := fun _ _ => True
    unramifiedG := fun _ _ => True
    satakeH := fun _ _ => ()
    satakeG := fun _ _ => () }
  obtain ⟨Pi, _⟩ := @h ℚ inferInstance inferInstance D ()
  exact Pi.elim
