import OMAStatements.S_mo_278007

open OMA.S_mo_278007

theorem OMA.solution : type_of% @OMA.S_mo_278007.main := by
  intro B I top D C hd cover irr smooth U ho hu
  obtain ⟨x, hx⟩ := hu
  obtain ⟨i, hi⟩ := cover x
  obtain ⟨y, hy, hdy⟩ := smooth i
  obtain ⟨z, _, hz, hdz⟩ := irr i U Dᶜ ho hd.isOpen_compl ⟨x, hi, hx⟩ ⟨y, hy, hdy⟩
  exact ⟨z, hz, hdz⟩
