import OMAStatements.S_mo_375207

theorem OMA.solution : type_of% @OMA.S_mo_375207.main := by
  classical
  intro S A W B C i u l r j push a w ha he inj
  obtain ⟨h, hl, hr⟩ := push (fun x => if x = a then true else false) (fun _ => false)
    (fun s => if_neg (fun e => ha ⟨s, e⟩))
  have eq := congrArg h (inj he)
  rw [hl, hr, if_pos rfl] at eq
  cases eq
