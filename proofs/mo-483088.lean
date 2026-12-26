import OMAStatements.S_mo_483088

theorem OMA.solution : type_of% @OMA.S_mo_483088.main := by
  classical
  intro I rank A _
  refine ⟨fun r => if h : ∃ y, A r y then h.choose else fun _ => 0, fun x hx => ?_⟩
  simp only [dif_pos hx]
  exact hx.choose_spec
