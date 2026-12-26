import OMAStatements.S_mo_373825

theorem OMA.solution : type_of% @OMA.S_mo_373825.main := by
  intro P S _ _ d dim fdim st co fs fc bad hb hs hc h
  apply (Set.infinite_univ.diff (Set.finite_iUnion hb)).mono
  intro p hp s i
  have hn : p ∉ bad s := fun hm => hp.2 (Set.mem_iUnion.mpr ⟨s, hm⟩)
  obtain ⟨hd, hst, hco⟩ := h p s hn
  constructor
  · intro hi
    have := hs s _ (hst i hi)
    omega
  · intro hi
    have := hc s _ (hco i hi)
    omega
