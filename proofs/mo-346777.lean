import OMAStatements.S_mo_346777

theorem OMA.solution : type_of% @OMA.S_mo_346777.main := by
  intro f hf hm
  refine ⟨fun z => (1 - z.1) * f z.2, by fun_prop, ?_, ?_, ?_⟩
  · intro x
    simp
  · intro t ht x hx
    have h := hm hx
    exact ⟨mul_nonneg (sub_nonneg.mpr ht.2) h.1,
      (mul_le_of_le_one_left h.1 (sub_le_self _ ht.1)).trans h.2⟩
  · intro x _
    simp
