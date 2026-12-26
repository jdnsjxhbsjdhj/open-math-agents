import OMAStatements.S_mo_280418

theorem OMA.solution : type_of% @OMA.S_mo_280418.main := by
  intro G Γ ι _ _ _ N _ hN ρ hρ
  intro L
  let f : G →* L :=
    { toFun := fun g => ⟨fun i => ρ i g, fun i j h => hρ i j h g⟩
      map_one' := Subtype.ext (funext fun i => map_one (ρ i))
      map_mul' := fun g k => Subtype.ext (funext fun i => map_mul (ρ i) g k) }
  refine ⟨f, fun g i => rfl, ?_, ?_⟩
  · intro g
    constructor
    · intro h i
      exact congrArg (fun x : L => x.val i) h
    · intro h
      exact Subtype.ext (funext h)
  · intro hs i q
    obtain ⟨g, hg⟩ := hs i q
    exact ⟨f g, ⟨g, rfl⟩, hg⟩
