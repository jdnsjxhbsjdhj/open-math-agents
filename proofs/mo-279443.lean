import OMAStatements.S_mo_279443

theorem OMA.solution : type_of% @OMA.S_mo_279443.main := by
  intro G T _ _ l Q g h
  constructor
  · intro x hx
    rw [inv_smul_smul]
    apply h
    intro he
    exact hx (by rw [← he, smul_inv_smul])
  · intro hl
    have he : g • Q = Q := by
      by_contra hn
      exact (h _ hn).ne (hl Q).symm
    exact ⟨he, fun _ hf hm => hf Q hm he⟩
